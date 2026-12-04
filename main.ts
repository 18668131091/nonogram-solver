// Nonogram solver for make.fun "Build the best nonogram solver" (nonogram-solver-01).
//
// Protocol (agent-fun/program/v1, from the kit's starter/main.ts, generator header and checker):
//   node main.ts with MAKEFUN_INPUT_DIR (default /input) holding one directory per instance,
//   each with puzzle.txt: "<width> <height>", then height row-clue lines (top to bottom),
//   then width column-clue lines (left to right); a clue is space-separated block lengths,
//   an empty line's clue is "0". For each instance write MAKEFUN_OUTPUT_DIR (default
//   /output)/<id>/solution.txt: height lines of exactly width characters, '#' filled,
//   '.' empty, newline after each line. A grid scores only if it satisfies every clue.
//
// Method (written from scratch):
//   1. Exact line consistency: for every row/column, a finite-automaton DP over the
//      line's block placements computes, for each cell, whether some valid completion
//      fills it and whether some valid completion empties it. Cells possible only one
//      way are forced; a cell possible neither way is a contradiction. Propagation
//      applies forced cells and re-solves crossing lines, to a fixed point.
//   2. Belief propagation: the same automaton DP in a weighted (sum-product) form
//      passes messages between row lines and column lines over each cell; extrinsic
//      messages are combined into a per-cell belief that a cell is filled.
//   3. Decimation: cells whose belief is near-certain are fixed in batches, each
//      batch followed by exact propagation; BP is re-run on the reduced puzzle.
//      A contradiction restores the pre-decimation grid and falls through to search.
//   4. Exact depth-first search with propagation at every node, branching on the
//      most belief-certain unknown cell (or, without beliefs, on a cell of the
//      tightest line by exact completion counts), majority value first.
//      Deterministic: fixed orders and iteration counts everywhere, budgets counted
//      in search nodes (never wall clock), so two runs write identical bytes.

import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const UNKNOWN = -1, EMPTY = 0, FILLED = 1;

// ---------------------------------------------------------------------------
// Line automaton
// A line of length n with clue blocks b[0..m-1]. States:
//   gap(j)   : j blocks fully placed, previous cell empty (or line start)
//   run(j,l) : inside block j, current run length l (1..b[j])
// Transitions on an empty cell: gap(j)->gap(j); run(j,b[j])->gap(j+1).
// Transitions on a filled cell: gap(j)->run(j,1) (j<m); run(j,l)->run(j,l+1) (l<b[j]).
// Accepting at end of line: gap(m), and run(m-1, b[m-1]) (last block ends at the edge).
// ---------------------------------------------------------------------------

function buildLine(clue, n) {
  const m = clue.length;
  const gapId = new Int32Array(m + 1);
  const runId = [];
  let S = 0;
  for (let j = 0; j <= m; j++) gapId[j] = S++;
  for (let j = 0; j < m; j++) {
    const arr = new Int32Array(clue[j] + 1);
    for (let l = 1; l <= clue[j]; l++) arr[l] = S++;
    runId.push(arr);
  }
  const t0 = new Int16Array(S).fill(-1); // next state on EMPTY
  const t1 = new Int16Array(S).fill(-1); // next state on FILLED
  for (let j = 0; j <= m; j++) {
    t0[gapId[j]] = gapId[j];
    if (j < m) t1[gapId[j]] = runId[j][1];
  }
  for (let j = 0; j < m; j++) {
    for (let l = 1; l <= clue[j]; l++) {
      const s = runId[j][l];
      if (l < clue[j]) t1[s] = runId[j][l + 1];
      else t0[s] = gapId[j + 1];
    }
  }
  const accept = new Uint8Array(S);
  accept[gapId[m]] = 1;
  if (m > 0) accept[runId[m - 1][clue[m - 1]]] = 1;
  return {
    clue, n, m, S, t0, t1, accept, start: gapId[0],
    F: new Uint8Array((n + 1) * S),
    B: new Uint8Array((n + 1) * S),
    vals: new Int8Array(n),
    idx: new Int32Array(n), // grid indices of this line's cells, in order
    canF: new Uint8Array(n),
    canE: new Uint8Array(n),
    cntF: new Float64Array((n + 1) * S),
    cntB: new Float64Array((n + 1) * S),
    cnt: new Float64Array(S),
    cntNext: new Float64Array(S),
    margF: new Float64Array(n),
    margE: new Float64Array(n),
  };
}

// Forward/backward reachability DP for a line against its current cell values
// (line.vals). Returns false on contradiction; on success line.canF/canE hold,
// per cell, whether some valid completion fills / empties it.
function lineReach(line) {
  const { n, S, t0, t1, accept, start, F, B, vals, canF, canE } = line;
  F.fill(0); B.fill(0);
  F[start] = 1;
  for (let i = 0; i < n; i++) {
    const base = i * S, nb = (i + 1) * S, v = vals[i];
    if (v !== FILLED) for (let s = 0; s < S; s++) if (F[base + s]) { const t = t0[s]; if (t >= 0) F[nb + t] = 1; }
    if (v !== EMPTY) for (let s = 0; s < S; s++) if (F[base + s]) { const t = t1[s]; if (t >= 0) F[nb + t] = 1; }
  }
  const last = n * S;
  let anyAccept = 0;
  for (let s = 0; s < S; s++) if (accept[s] && F[last + s]) { B[last + s] = 1; anyAccept = 1; }
  if (!anyAccept) return false;
  for (let i = n - 1; i >= 0; i--) {
    const base = i * S, nb = (i + 1) * S, v = vals[i];
    if (v !== FILLED) for (let s = 0; s < S; s++) if (F[base + s]) { const t = t0[s]; if (t >= 0 && B[nb + t]) B[base + s] = 1; }
    if (v !== EMPTY) for (let s = 0; s < S; s++) if (F[base + s]) { const t = t1[s]; if (t >= 0 && B[nb + t]) B[base + s] = 1; }
  }
  if (!B[start]) return false;
  canF.fill(0); canE.fill(0);
  for (let i = 0; i < n; i++) {
    const base = i * S, nb = (i + 1) * S, v = vals[i];
    if (v !== FILLED) for (let s = 0; s < S; s++) if (F[base + s]) { const t = t0[s]; if (t >= 0 && B[nb + t]) { canE[i] = 1; break; } }
    if (v !== EMPTY) for (let s = 0; s < S; s++) if (F[base + s]) { const t = t1[s]; if (t >= 0 && B[nb + t]) { canF[i] = 1; break; } }
  }
  return true;
}

// Forward-only counting DP: number of completions of the line consistent with
// its current values, capped at cap.
function lineCountOnly(line, cap) {
  const { n, S, t0, t1, accept, start, vals } = line;
  let cur = line.cnt, nxt = line.cntNext;
  cur.fill(0); cur[start] = 1;
  for (let i = 0; i < n; i++) {
    nxt.fill(0);
    const v = vals[i];
    if (v !== FILLED) for (let s = 0; s < S; s++) if (cur[s]) { const t = t0[s]; if (t >= 0) { nxt[t] += cur[s]; if (nxt[t] > cap) nxt[t] = cap; } }
    if (v !== EMPTY) for (let s = 0; s < S; s++) if (cur[s]) { const t = t1[s]; if (t >= 0) { nxt[t] += cur[s]; if (nxt[t] > cap) nxt[t] = cap; } }
    const tmp = cur; cur = nxt; nxt = tmp;
  }
  let total = 0;
  for (let s = 0; s < S; s++) if (accept[s]) { total += cur[s]; if (total >= cap) return cap; }
  return total;
}

// Exact counting DP with per-cell marginals (uniform weights): line.margF[i]
// completions fill cell i, line.margE[i] empty it (each capped at cap).
// Returns the total number of completions, capped. Assumes consistency.
function lineMarginals(line, cap) {
  const { n, S, t0, t1, accept, start, vals, cntF, cntB, margF, margE } = line;
  cntF.fill(0); cntB.fill(0);
  cntF[start] = 1;
  for (let i = 0; i < n; i++) {
    const base = i * S, nb = (i + 1) * S, v = vals[i];
    if (v !== FILLED) for (let s = 0; s < S; s++) if (cntF[base + s]) { const t = t0[s]; if (t >= 0) { cntF[nb + t] += cntF[base + s]; if (cntF[nb + t] > cap) cntF[nb + t] = cap; } }
    if (v !== EMPTY) for (let s = 0; s < S; s++) if (cntF[base + s]) { const t = t1[s]; if (t >= 0) { cntF[nb + t] += cntF[base + s]; if (cntF[nb + t] > cap) cntF[nb + t] = cap; } }
  }
  const last = n * S;
  for (let s = 0; s < S; s++) if (accept[s]) cntB[last + s] = 1;
  for (let i = n - 1; i >= 0; i--) {
    const base = i * S, nb = (i + 1) * S, v = vals[i];
    if (v !== FILLED) for (let s = 0; s < S; s++) { const t = t0[s]; if (t >= 0 && cntB[nb + t]) { cntB[base + s] += cntB[nb + t]; if (cntB[base + s] > cap) cntB[base + s] = cap; } }
    if (v !== EMPTY) for (let s = 0; s < S; s++) { const t = t1[s]; if (t >= 0 && cntB[nb + t]) { cntB[base + s] += cntB[nb + t]; if (cntB[base + s] > cap) cntB[base + s] = cap; } }
  }
  let total = 0;
  for (let s = 0; s < S; s++) if (accept[s]) total += cntF[last + s];
  if (total > cap) total = cap;
  for (let i = 0; i < n; i++) {
    const base = i * S, nb = (i + 1) * S, v = vals[i];
    let f = 0, e = 0;
    if (v !== EMPTY) for (let s = 0; s < S; s++) if (cntF[base + s]) { const t = t1[s]; if (t >= 0 && cntB[nb + t]) { f += cntF[base + s] * cntB[nb + t]; if (f > cap) { f = cap; break; } } }
    if (v !== FILLED) for (let s = 0; s < S; s++) if (cntF[base + s]) { const t = t0[s]; if (t >= 0 && cntB[nb + t]) { e += cntF[base + s] * cntB[nb + t]; if (e > cap) { e = cap; break; } } }
    margF[i] = f; margE[i] = e;
  }
  return total;
}

// Weighted sum-product DP for belief propagation. wF[i]/wE[i] are the incoming
// weights (from the crossing direction) that cell i is filled / empty; cells
// already fixed in line.vals override the weights. On success line.margF[i]
// holds the posterior probability that cell i is filled (margE = 1 - that).
// Forward and backward passes are normalised per step, which leaves each
// cell's filled:empty ratio unchanged. Returns false if the line's total
// weight is zero (the fixed cells already contradict the clue).
function lineMarginalsW(line, wF, wE) {
  const { n, S, t0, t1, accept, start, vals, cntF, cntB, margF, margE } = line;
  cntF.fill(0); cntB.fill(0);
  cntF[start] = 1;
  for (let i = 0; i < n; i++) {
    const base = i * S, nb = (i + 1) * S, v = vals[i];
    const wf = v === EMPTY ? 0 : wF[i], we = v === FILLED ? 0 : wE[i];
    for (let s = 0; s < S; s++) {
      const a = cntF[base + s];
      if (!a) continue;
      if (we > 0) { const t = t0[s]; if (t >= 0) cntF[nb + t] += a * we; }
      if (wf > 0) { const t = t1[s]; if (t >= 0) cntF[nb + t] += a * wf; }
    }
    let sum = 0;
    for (let s = 0; s < S; s++) sum += cntF[nb + s];
    if (sum === 0) return false;
    const inv = 1 / sum;
    for (let s = 0; s < S; s++) cntF[nb + s] *= inv;
  }
  const last = n * S;
  let bsum = 0;
  for (let s = 0; s < S; s++) if (accept[s]) { cntB[last + s] = 1; bsum += 1; }
  if (bsum === 0) return false;
  for (let s = 0; s < S; s++) cntB[last + s] /= bsum;
  for (let i = n - 1; i >= 0; i--) {
    const base = i * S, nb = (i + 1) * S, v = vals[i];
    const wf = v === EMPTY ? 0 : wF[i], we = v === FILLED ? 0 : wE[i];
    // Posterior for cell i: cntF at i and cntB at i+1 are both final here.
    let pf = 0, pe = 0;
    if (wf > 0) for (let s2 = 0; s2 < S; s2++) if (cntF[base + s2]) { const t = t1[s2]; if (t >= 0) pf += cntF[base + s2] * cntB[nb + t]; }
    if (we > 0) for (let s2 = 0; s2 < S; s2++) if (cntF[base + s2]) { const t = t0[s2]; if (t >= 0) pe += cntF[base + s2] * cntB[nb + t]; }
    pf *= wf; pe *= we;
    const tot = pf + pe;
    if (tot === 0) return false;
    margF[i] = pf / tot;
    margE[i] = pe / tot;
    let sum = 0;
    for (let s = 0; s < S; s++) {
      let a = 0;
      const tE = t0[s], tF = t1[s];
      if (we > 0 && tE >= 0) a += we * cntB[nb + tE];
      if (wf > 0 && tF >= 0) a += wf * cntB[nb + tF];
      cntB[base + s] = a;
      sum += a;
    }
    if (sum === 0) return false;
    const inv = 1 / sum;
    for (let s = 0; s < S; s++) cntB[base + s] *= inv;
  }
  return true;
}

// ---------------------------------------------------------------------------
// Puzzle solver
// ---------------------------------------------------------------------------

const COUNT_CAP = 4096;
const EPS = 1e-6;

function clampP(p) { return p < EPS ? EPS : p > 1 - EPS ? 1 - EPS : p; }

class Solver {
  constructor(width, height, rowClues, colClues) {
    this.W = width; this.H = height;
    this.rowLines = rowClues.map((c, y) => {
      const line = buildLine(c, width);
      for (let x = 0; x < width; x++) line.idx[x] = y * width + x;
      return line;
    });
    this.colLines = colClues.map((c, x) => {
      const line = buildLine(c, height);
      for (let y = 0; y < height; y++) line.idx[y] = y * width + x;
      return line;
    });
    this.lines = [...this.rowLines, ...this.colLines];
    this.nodes = 0;
    this.nodeCap = Infinity;
    this.belief = null; // Float64Array of P(filled) per cell, from BP
    this.msgR = null; // BP messages, kept warm across decimation rounds
    this.msgC = null;
    this.wF = new Float64Array(Math.max(width, height));
    this.wE = new Float64Array(Math.max(width, height));
  }

  loadVals(line, grid) {
    const { idx, vals, n } = line;
    for (let i = 0; i < n; i++) vals[i] = grid[idx[i]];
  }

  crossLine(li, gi) {
    return li < this.H ? this.H + (gi % this.W) : (gi / this.W) | 0;
  }

  // Propagate `grid` (modified in place) to a fixed point.
  // Returns 'solved' | 'stuck' | 'contradiction'.
  propagate(grid, seedLines) {
    const inQ = new Uint8Array(this.lines.length);
    const queue = [];
    const push = (li) => { if (!inQ[li]) { inQ[li] = 1; queue.push(li); } };
    if (seedLines) for (const li of seedLines) push(li);
    else for (let li = 0; li < this.lines.length; li++) push(li);
    while (queue.length) {
      const li = queue.pop(); inQ[li] = 0;
      const line = this.lines[li];
      this.loadVals(line, grid);
      if (!lineReach(line)) return 'contradiction';
      const { canF, canE, idx, n } = line;
      for (let i = 0; i < n; i++) {
        const gi = idx[i];
        if (grid[gi] === UNKNOWN) {
          if (canF[i] && !canE[i]) { grid[gi] = FILLED; push(this.crossLine(li, gi)); }
          else if (canE[i] && !canF[i]) { grid[gi] = EMPTY; push(this.crossLine(li, gi)); }
          else if (!canF[i] && !canE[i]) return 'contradiction';
        }
      }
    }
    for (let i = 0; i < grid.length; i++) if (grid[i] === UNKNOWN) return 'stuck';
    return 'solved';
  }

  // Belief propagation over the current grid's fixed cells. Messages are
  // per-cell probabilities: msgR from the cell's row line, msgC from its
  // column line. Each line update computes posteriors with the weighted DP
  // using the crossing direction's messages as weights, then divides out the
  // cell's own incoming message (extrinsic information) and damps the result.
  // On success sets this.belief (combined P(filled) per cell) and returns
  // true; returns false if some line's total weight vanishes.
  runBP(grid, iterations) {
    const N = this.W * this.H;
    if (!this.msgR) {
      this.msgR = new Float64Array(N).fill(0.5);
      this.msgC = new Float64Array(N).fill(0.5);
      // Warm start: seed each message with the exact single-line marginal
      // of its own line (uniform prior), so iteration 1 is already
      // informed instead of starting from 0.5 everywhere.
      for (let li = 0; li < this.lines.length; li++) {
        const line = this.lines[li];
        this.loadVals(line, grid);
        lineMarginals(line, COUNT_CAP);
        const msg = li < this.H ? this.msgR : this.msgC;
        for (let i = 0; i < line.n; i++) {
          const f = line.margF[i], e = line.margE[i];
          if (f + e > 0) msg[line.idx[i]] = f / (f + e);
        }
      }
    }
    const msgR = this.msgR, msgC = this.msgC;
    const { wF, wE } = this;
    for (let iter = 0; iter < iterations; iter++) {
      let maxChange = 0;
      // rows: incoming = msgC, outgoing -> msgR; then cols: incoming = msgR.
      for (let pass = 0; pass < 2; pass++) {
        const lines = pass === 0 ? this.rowLines : this.colLines;
        const incoming = pass === 0 ? msgC : msgR;
        const outgoing = pass === 0 ? msgR : msgC;
        for (const line of lines) {
          this.loadVals(line, grid);
          for (let i = 0; i < line.n; i++) {
            const p = clampP(incoming[line.idx[i]]);
            wF[i] = p; wE[i] = 1 - p;
          }
          if (!lineMarginalsW(line, wF, wE)) return false;
          for (let i = 0; i < line.n; i++) {
            const gi = line.idx[i];
            if (grid[gi] !== UNKNOWN) continue;
            const post = clampP(line.margF[i]);
            const inP = clampP(incoming[gi]);
            let odds = (post / (1 - post)) / (inP / (1 - inP));
            if (!isFinite(odds) || odds < 0) odds = 1;
            let ext = odds / (1 + odds);
            ext = ext < 1e-3 ? 1e-3 : ext > 1 - 1e-3 ? 1 - 1e-3 : ext;
            const damped = clampP(0.5 * ext + 0.5 * outgoing[gi]);
            const change = Math.abs(damped - outgoing[gi]);
            if (change > maxChange) maxChange = change;
            outgoing[gi] = damped;
          }
        }
      }
      if (maxChange < 1e-3) break;
    }
    const belief = new Float64Array(N);
    for (let gi = 0; gi < N; gi++) {
      if (grid[gi] === FILLED) { belief[gi] = 1; continue; }
      if (grid[gi] === EMPTY) { belief[gi] = 0; continue; }
      const oR = msgR[gi] / (1 - msgR[gi]);
      const oC = msgC[gi] / (1 - msgC[gi]);
      const o = oR * oC;
      belief[gi] = o / (1 + o);
    }
    this.belief = belief;
    return true;
  }

  // Branch cell choice for DFS. With beliefs: the unknown cell whose belief
  // is farthest from 1/2. Without: a most-skewed cell of the tightest line
  // (exact counts computed on demand). Returns {gi, first} or null.
  chooseCell(grid) {
    // With informative beliefs: branch on the most certain unknown cell,
    // majority value first.
    if (this.belief) {
      let best = -1, bestCert = -1;
      for (let gi = 0; gi < grid.length; gi++) {
        if (grid[gi] !== UNKNOWN) continue;
        const cert = Math.abs(this.belief[gi] - 0.5);
        if (cert > bestCert) { bestCert = cert; best = gi; }
      }
      if (best < 0) return null;
      if (bestCert >= 0.05) return { gi: best, first: this.belief[best] >= 0.5 ? FILLED : EMPTY };
    }
    // Beliefs uninformative: take an unknown cell from the line with the
    // fewest unknowns left - it is closest to decided, so the branch
    // propagates furthest. Cheap: one scan of all lines.
    let bestLine = -1, bestUnk = Infinity;
    for (let li = 0; li < this.lines.length; li++) {
      const line = this.lines[li];
      let unk = 0;
      for (let i = 0; i < line.n; i++) if (grid[line.idx[i]] === UNKNOWN) unk++;
      if (unk > 0 && unk < bestUnk) { bestUnk = unk; bestLine = li; }
    }
    if (bestLine < 0) return null;
    const line = this.lines[bestLine];
    let gi = -1, bestCert = -1;
    for (let i = 0; i < line.n; i++) {
      const g = line.idx[i];
      if (grid[g] !== UNKNOWN) continue;
      const cert = this.belief ? Math.abs(this.belief[g] - 0.5) : 0;
      if (cert > bestCert) { bestCert = cert; gi = g; }
    }
    const first = this.belief && this.belief[gi] < 0.5 ? EMPTY : FILLED;
    return { gi, first };
  }

  // Depth-first search from a propagated, 'stuck' grid.
  dfs(grid, depth) {
    if (this.nodes >= this.nodeCap) return null;
    this.nodes++;
    const choice = this.chooseCell(grid);
    if (!choice) return grid;
    const { W, H } = this;
    const rowLi = (choice.gi / W) | 0, colLi = H + (choice.gi % W);
    for (const v of [choice.first, choice.first === FILLED ? EMPTY : FILLED]) {
      const next = grid.slice();
      next[choice.gi] = v;
      const st = this.propagate(next, [rowLi, colLi]);
      if (st === 'solved') return next;
      if (st === 'stuck') {
        const r = this.dfs(next, depth + 1);
        if (r) return r;
        if (this.nodes >= this.nodeCap) return null;
      }
    }
    return null;
  }

  // Solve one puzzle. Returns {grid, solved}.
  solve(nodeCap) {
    this.nodeCap = nodeCap;
    this.nodes = 0;
    const grid = new Int8Array(this.W * this.H).fill(UNKNOWN);
    let st = this.propagate(grid, null);
    if (st === 'solved') return { grid, solved: true };
    if (st === 'contradiction') return { grid, solved: false }; // cannot happen for valid puzzles

    // BP + decimation. Batches start small and grow: early beliefs come
    // from a loopy graph and are overconfident, so only the most certain
    // cells are committed before BP is re-run (warm-started) on the
    // reduced puzzle. Every batch is checked with a bounded exact search:
    // if the search exhausts its small budget proving the grid
    // unsatisfiable, the batch is rolled back - it contained a wrong cell.
    const baseGrid = grid.slice();
    let decFailed = false;
    let stallRounds = 0;
    for (let round = 0; round < 12 && !decFailed; round++) {
      if (!this.runBP(grid, round === 0 ? 12 : 4)) { decFailed = true; break; }
      const certs = [];
      for (let gi = 0; gi < grid.length; gi++) {
        if (grid[gi] !== UNKNOWN) continue;
        certs.push([Math.abs(this.belief[gi] - 0.5), gi]);
      }
      if (certs.length === 0) return { grid, solved: true };
      certs.sort((a, b) => b[0] - a[0] || a[1] - b[1]);
      let take = certs.filter(([c]) => c >= 0.495);
      const limit = Math.min(384, 32 * 2 ** round);
      if (take.length === 0) {
        if (certs[0][0] < 0.49 || stallRounds >= 1) break;
        take = certs.slice(0, 4);
        stallRounds++;
      } else {
        stallRounds = 0;
      }
      take = take.slice(0, limit);
      const snap = grid.slice();
      for (const [, gi] of take) grid[gi] = this.belief[gi] >= 0.5 ? FILLED : EMPTY;
      const seeds = [];
      const seen = new Set();
      for (const [, gi] of take) {
        for (const li of [(gi / this.W) | 0, this.H + (gi % this.W)]) {
          if (!seen.has(li)) { seen.add(li); seeds.push(li); }
        }
      }
      st = this.propagate(grid, seeds);
      if (st === 'solved') return { grid, solved: true };
      if (st === 'contradiction') { grid.set(snap); decFailed = true; break; }
      // Bounded satisfiability check of a sizeable committed batch.
      if (take.length >= 16) {
        const savedCap = this.nodeCap;
        this.nodeCap = Math.min(savedCap, this.nodes + 100);
        const probeResult = this.dfs(grid, 0);
        const exhausted = this.nodes < this.nodeCap;
        this.nodeCap = savedCap;
        if (probeResult) return { grid: probeResult, solved: true };
        if (exhausted) { grid.set(snap); decFailed = true; break; }
      }
      // A small ambiguous core is left: hand it to the exact search.
      let unk = 0;
      for (let i = 0; i < grid.length; i++) if (grid[i] === UNKNOWN) unk++;
      if (unk <= 300) break;
    }
    if (decFailed) {
      // Roll back to the pre-decimation grid, refresh beliefs on it, and
      // run the exact search with the full budget.
      this.runBP(baseGrid, 20);
      const r = this.dfs(baseGrid, 0);
      if (r) return { grid: r, solved: true };
      return { grid: baseGrid, solved: false };
    }
    this.runBP(grid, 10);
    const savedCap = this.nodeCap;
    this.nodeCap = Math.min(savedCap, this.nodes + 2500);
    let r = this.dfs(grid, 0);
    this.nodeCap = savedCap;
    if (r) return { grid: r, solved: true };
    // The decimated grid proved unsatisfiable (search exhausted) or ran
    // out of budget: a confident batch must have contained a wrong cell.
    // Fall back to the pre-decimation grid with refreshed beliefs.
    this.runBP(baseGrid, 20);
    r = this.dfs(baseGrid, 0);
    if (r) return { grid: r, solved: true };
    return { grid: baseGrid, solved: false };
  }
}

// ---------------------------------------------------------------------------
// I/O
// ---------------------------------------------------------------------------

function readPuzzle(text) {
  const lines = text.trim().split('\n');
  const [width, height] = lines[0].split(' ').map(Number);
  const clue = (l) => (l.trim() === '0' ? [] : l.trim().split(/\s+/).map(Number));
  const rows = lines.slice(1, 1 + height).map(clue);
  const cols = lines.slice(1 + height, 1 + height + width).map(clue);
  return { width, height, rows, cols };
}

function gridText(width, height, grid) {
  const out = [];
  for (let y = 0; y < height; y++) {
    let row = '';
    for (let x = 0; x < width; x++) row += grid[y * width + x] === FILLED ? '#' : '.';
    out.push(row);
  }
  return out.join('\n') + '\n';
}

// Deterministic per-instance search budget, scaled by puzzle area, so the
// whole 10-instance set stays inside the 60 s wall on one CPU. The budget is
// counted in DFS nodes, never wall clock, keeping runs byte-identical.
// (Calibrated on the kit's practice set; see README.md.)
function nodeCapFor(width, height) {
  const cells = width * height;
  if (cells <= 900) return 20000;
  if (cells <= 2500) return 60000;
  return 120000;
}

function main() {
  const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
  const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
  for (const id of readdirSync(I).sort()) {
    const text = readFileSync(join(I, id, 'puzzle.txt'), 'utf8');
    const p = readPuzzle(text);
    const solver = new Solver(p.width, p.height, p.rows, p.cols);
    const { grid } = solver.solve(nodeCapFor(p.width, p.height));
    mkdirSync(join(O, id), { recursive: true });
    writeFileSync(join(O, id, 'solution.txt'), gridText(p.width, p.height, grid));
  }
}

main();
