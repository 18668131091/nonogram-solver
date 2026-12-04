# Nonogram Solver — make.fun bounty entry

Competition-grade nonogram solver for the make.fun bounty
"Build the best nonogram solver"
(https://make.fun/bounty/nonogram-solver-01-run-20261202).
Single file, no dependencies: `main.ts` (25 KB, plain JavaScript in a
`.ts` file, Node standard library only).

## How to run

The program follows the competition contract exactly:

```
MAKEFUN_INPUT_DIR=/input MAKEFUN_OUTPUT_DIR=/output node main.ts
```

- Input: `<MAKEFUN_INPUT_DIR>/<instance-id>/puzzle.txt` per instance
  (defaults: `/input`, `/output`). First line `"<width> <height>"`, then
  `height` row-clue lines (top to bottom), then `width` column-clue
  lines; a clue is space-separated block lengths, `0` for an empty line.
- Output: `<MAKEFUN_OUTPUT_DIR>/<instance-id>/solution.txt` — `height`
  lines of exactly `width` characters, `#` filled / `.` empty.
- Limits respected: 1 CPU, 512 MB RAM, 60 s for the whole 10-instance
  set. Output is deterministic: two runs produce byte-identical files
  (no randomness, no wall-clock-dependent branching anywhere; all
  budgets are deterministic node/iteration counts).

## Design

The scoring is all-or-nothing per instance (1000 points iff the grid
satisfies every clue), and the generator deliberately keeps only
puzzles that pure line solving cannot finish — so the solver is built
as an exact pipeline with increasingly powerful stages:

1. **Exact line propagation.** Each line is a finite automaton over
   (block, offset) states. A forward/backward reachability DP over the
   automaton computes, for every cell, whether any completion of the
   line through the current partial grid can set it filled/empty;
   forced cells are assigned and cascaded through a queue until a
   fixpoint (or contradiction). This is full line consistency, stronger
   than the classic overlap rule.
2. **Belief propagation.** The same automaton DP, weighted: a
   sum-product pass per line (per-step normalization, extrinsic
   messages, damping 0.5, messages clamped away from 0/1) yields a
   per-cell probability of being filled. Messages are warm-started from
   the exact single-line marginals and persist across rounds.
3. **Decimation.** The most certain cells (belief ≥ 99.5%) are committed
   in growing batches (32 → 384), with exact propagation after each
   batch and BP re-run (warm) between rounds. Sizeable batches are
   guarded by a bounded exact search: if the search *exhausts* its
   budget proving the grid unsatisfiable, the batch is rolled back.
   When ≤ 300 unknowns remain, the rest is handed to exact search.
4. **Guided DFS fallback.** Depth-first search with full propagation at
   every node, branching on the most belief-certain unknown cell
   (majority value first), or — when beliefs are uninformative — on a
   cell of the line with the fewest unknowns. If the decimated grid
   proves unsatisfiable, the search restarts from the pre-decimation
   grid with beliefs refreshed (the warm BP messages retain useful
   information from the decimation rounds). Deterministic node caps by
   puzzle area (20k / 15k / 9k) bound the worst case per instance.

## Test results

Official practice set (from the bounty dev kit, scored with the kit's
own checker `program/scorer/checker/check.mjs`):

| instance | size | result |
|---|---|---|
| i001 | 22×17 | 1000 |
| i002 | 23×20 | 1000 |
| i003 | 30×24 | 1000 |
| i004 | 26×21 | 1000 |
| i005 | 44×43 | 1000 |
| i006 | 49×40 | 1000 |
| i007 | 61×66 | 1000 |
| i008 | 60×67 | 1000 |
| i009 | 65×69 | 1000 |
| i010 | 65×68 | 1000 |
| **total** | | **1,000,000 / 1,000,000** |

- Whole 10-instance practice set in one process: **≈ 7–16 s**
  (limit: 60 s), all instances solved.
- House baseline `line-guess 1.0.0` on the same set: **200,000**
  (solves only i001 and i003) — the entry beats it by 5×.
- Determinism verified: two consecutive runs produce byte-identical
  output trees (`diff -r` clean).

Local harness (`node test-harness.mjs`): generates a seeded
10-instance set (2 each of 10×10, 15×15, 20×20, 25×25, 30×30 random
bitmaps at density 0.55, clues derived), solves it through the real
env-var interface, and independently re-verifies every solution's
clues. Result: **10/10 solved, 0.32 s total**. (These unfiltered
random puzzles are easier than the competition's, which are selected
to resist line solving; the practice set above is the representative
benchmark.)

## Files

- `main.ts` — the solver (the submission artifact).
- `test-harness.mjs` — seeded random-instance generator + verifier.
- `kit/` — the official bounty dev kit, kept for reference only
  (rules, generator, scorer, practice set). Not part of the submission.
