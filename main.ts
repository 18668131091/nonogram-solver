import{mkdirSync as Mk,readdirSync as Rd,readFileSync as Rf,writeFileSync as Wf}from'node:fs'
let W,H,Z,U,V,Y,j,k,u,v,bn=0,bt=0
let A=(c,ix)=>{let m=c.length,n=ix.length,S=m+2,p=m+1,s=m+1,q,l;for(let b of c)S+=b
let z=new Int16Array(S).fill(S-1),o=new Int16Array(S).fill(S-1)
for(q=0;q<=m;q++){z[q]=q;if(q<m){o[q]=p;p+=c[q]}}
for(q=0;q<m;q++)for(l=1;l<=c[q];l++){if(l<c[q])o[s]=s+1;else z[s]=q+1;s++}
return{i:ix,n,S,a:m,z,o,F:new Uint8Array((n+1)*S),B:new Uint8Array((n+1)*S),P:new Float64Array((n+1)*S),Q:new Float64Array((n+1)*S),x:new Uint8Array(n),y:new Uint8Array(n),m:new Float64Array(n)}}
let D=(L,g)=>{let{n,S,a,z,o,F,B,i,x,y}=L,t,s,f,e
F.fill(0);B.fill(0);F[0]=1
for(t=0;t<n;t++){let v=g[i[t]],u2=t*S,w=u2+S
for(s=0;s<S;s++)if(F[u2+s]){if(v!=1)F[w+z[s]]=1;if(v!=2)F[w+o[s]]=1}}
let ok=0
for(s=0;s<S;s++)if((s==a||s==S-2)&&F[n*S+s]){B[n*S+s]=1;ok=1}
if(!ok)return 0
for(t=n-1;t>=0;t--){let v=g[i[t]],u2=t*S,w=u2+S
for(s=0;s<S;s++)if(F[u2+s]){if(v!=1&&B[w+z[s]])B[u2+s]=1;if(v!=2&&B[w+o[s]])B[u2+s]=1}}
if(!B[0])return 0
for(t=0;t<n;t++){let v=g[i[t]],u2=t*S,w=u2+S;f=0;e=0
for(s=0;s<S;s++)if(F[u2+s]){if(v!=1&&B[w+z[s]])e=1;if(v!=2&&B[w+o[s]])f=1}
x[t]=f;y[t]=e;if(!f&&!e)return 0}
return 1}
let E=(L,g,p,q)=>{let{n,S,a,z,o,P,Q,i,m}=L,t,s
P.fill(0);Q.fill(0);P[0]=1
for(t=0;t<n;t++){let v=g[i[t]],u2=t*S,w=u2+S,f=v==2?0:p[t],e=v==1?0:q[t],sm=0
for(s=0;s<S;s++){let X=P[u2+s];if(X){P[w+z[s]]+=X*e;P[w+o[s]]+=X*f}}
for(s=0;s<S;s++)sm+=P[w+s]
if(!sm)return 0
for(s=0;s<S;s++)P[w+s]/=sm}
let bs=0
for(s=0;s<S;s++)if(s==a||s==S-2){Q[n*S+s]=1;bs++}
if(!bs)return 0
for(s=0;s<S;s++)Q[n*S+s]/=bs
for(t=n-1;t>=0;t--){let v=g[i[t]],u2=t*S,w=u2+S,f=v==2?0:p[t],e=v==1?0:q[t],pf=0,pe=0,sm=0
for(s=0;s<S;s++)if(P[u2+s]){pf+=P[u2+s]*Q[w+o[s]];pe+=P[u2+s]*Q[w+z[s]]}
pf*=f;pe*=e
let tt=pf+pe
if(!tt)return 0
m[t]=pf/tt
for(s=0;s<S;s++){Q[u2+s]=e*Q[w+z[s]]+f*Q[w+o[s]];sm+=Q[u2+s]}
if(!sm)return 0
for(s=0;s<S;s++)Q[u2+s]/=sm}
return 1}
let C=p=>p<1e-6?1e-6:p>1-1e-6?1-1e-6:p
let G=(g,sd)=>{let q=[],nq=new Uint8Array(Z.length),ps=i=>{if(!nq[i]){nq[i]=1;q.push(i)}},li,L,t,gi
if(sd)sd.forEach(ps);else for(t=0;t<Z.length;t++)ps(t)
while(q.length){li=q.pop();L=Z[li];nq[li]=0
if(!D(L,g))return 0
for(t=0;t<L.n;t++){gi=L.i[t]
if(g[gi])continue
if(L.x[t]&&!L.y[t])g[gi]=1;else if(L.y[t]&&!L.x[t])g[gi]=2;else continue
ps(li<H?H+gi%W:(gi/W)|0)}}
return g.includes(0)?2:1}
let P=(g,it)=>{let N=W*H,t,w,li,L,ic,ou,f0,f1,mx
if(!U){U=new Float64Array(N).fill(.5);V=new Float64Array(N).fill(.5)
let on=new Float64Array(Math.max(W,H)).fill(1)
for(li=0;li<Z.length;li++){L=Z[li]
if(!E(L,g,on,on))return 0
let ms=li<H?U:V
for(t=0;t<L.n;t++)ms[L.i[t]]=L.m[t]}}
for(let r=0;r<it;r++){mx=0
for(w=0;w<2;w++){ic=w?U:V;ou=w?V:U;f0=w?H:0;f1=w?Z.length:H
for(li=f0;li<f1;li++){L=Z[li]
for(t=0;t<L.n;t++){let p=C(ic[L.i[t]]);u[t]=p;v[t]=1-p}
if(!E(L,g,u,v))return 0
for(t=0;t<L.n;t++){let gi=L.i[t]
if(g[gi])continue
let post=C(L.m[t]),ip=C(ic[gi]),od=post/(1-post)/(ip/(1-ip))
if(!isFinite(od)||od<0)od=1
let ex=od/(1+od);ex=ex<1e-3?1e-3:ex>1-1e-3?1-1e-3:ex
let dm=C(.5*ex+.5*ou[gi]),ch=Math.abs(dm-ou[gi])
if(ch>mx)mx=ch
ou[gi]=dm}}}
if(mx<1e-3)break}
Y=new Float64Array(N)
for(let gi=0;gi<N;gi++){if(g[gi]==1){Y[gi]=1;continue}if(g[gi]==2){Y[gi]=0;continue}
let oo=U[gi]/(1-U[gi])*(V[gi]/(1-V[gi]));Y[gi]=oo/(1+oo)}
return 1}
let M=g=>{if(Y){let b=-1,c=-1,d,e
for(d=0;d<g.length;d++){if(g[d])continue;e=Math.abs(Y[d]-.5);if(e>c){c=e;b=d}}
if(b>=0&&c>=.05)return[b,Y[b]>=.5?1:2]}
let bl=-1,bu=1e9,li,L,t,u2
for(li=0;li<Z.length;li++){L=Z[li];u2=0
for(t=0;t<L.n;t++)if(!g[L.i[t]])u2++
if(u2>0&&u2<bu){bu=u2;bl=li}}
if(bl<0)return null
L=Z[bl]
for(t=0;t<L.n;t++)if(!g[L.i[t]])return[L.i[t],Y&&Y[L.i[t]]<.5?2:1]
return null}
let F=g=>{if(j>=k||bn>=18000)return null
j++;bn++
let c=M(g);if(!c)return g
let[gi,fst]=c,sd=[(gi/W)|0,H+gi%W],w,nx,st,r
for(w of[fst,3-fst]){nx=g.slice();nx[gi]=w;st=G(nx,sd)
if(st==1)return nx
if(st==2){r=F(nx);if(r)return r;if(j>=k)return null}}
return null}
let PB=g=>{let tr=0,mv,cell,sd,a,b,sa,sb,st,i,s2,any
for(;;){mv=0
for(cell=0;cell<g.length;cell++){if(g[cell])continue
if(tr>5000||bt>=20000)return g.includes(0)?2:1
sd=[(cell/W)|0,H+cell%W];a=g.slice();a[cell]=1;tr++;bt++
sa=G(a,sd)
if(sa==1){g.set(a);return 1}
if(sa==0){g[cell]=2;st=G(g,sd);if(st!=2)return st;mv=1;continue}
b=g.slice();b[cell]=2;tr++;bt++
sb=G(b,sd)
if(sb==1){g.set(b);return 1}
if(sb==0){g[cell]=1;st=G(g,sd);if(st!=2)return st;mv=1;continue}
s2=new Set;any=0
for(i=0;i<g.length;i++)if(!g[i]&&a[i]&&a[i]==b[i]){g[i]=a[i];s2.add((i/W)|0);s2.add(H+i%W);any=1}
if(any){st=G(g,[...s2]);if(st!=2)return st;mv=1}}
if(!mv)return g.includes(0)?2:1}}
let FG=g=>{for(let i=0;i<g.length;i++)if(!g[i])g[i]=Y&&Y[i]<.5?2:1;return g}
let S=cp=>{k=j+cp
let g=new Int8Array(W*H),st=G(g,null)
if(st==1)return g
if(st==0)return FG(g)
let bg=g.slice(),df=0,sr=0,bf=0,rd,cs,tk,lim,sn,sd,sn2,u2,r,sv,gi,ps
for(rd=0;rd<12&&!df;rd++){if(!P(g,rd?4:12)){bf=1;break}
cs=[]
for(gi=0;gi<g.length;gi++)if(!g[gi])cs.push([Math.abs(Y[gi]-.5),gi])
if(!cs.length)return g
cs.sort((x,y)=>y[0]-x[0]||x[1]-y[1])
tk=cs.filter(([c])=>c>=.495);lim=Math.min(384,32*2**rd)
if(!tk.length){if(cs[0][0]<.49||sr>=1)break;tk=cs.slice(0,4);sr++}else sr=0
tk=tk.slice(0,lim);sn=g.slice()
for(let[,z2]of tk)g[z2]=Y[z2]>=.5?1:2
sd=[];sn2=new Set
for(let[,z2]of tk)for(let li of[(z2/W)|0,H+z2%W])if(!sn2.has(li)){sn2.add(li);sd.push(li)}
st=G(g,sd)
if(st==1)return g
if(st==0){g.set(sn);df=1;break}
if(tk.length>=16){sv=k;k=Math.min(k,j+100)
let pb=F(g),ex=j<k;k=sv
if(pb)return pb
if(ex){g.set(sn);df=1;break}}
u2=0;for(gi=0;gi<g.length;gi++)if(!g[gi])u2++
if(u2<=300)break}
ps=PB(g)
if(ps==1)return g
if(ps==2){if(!bf)P(g,10);r=F(g);if(r)return r}
if(j>=k||bn>=18000)return FG(g)
ps=PB(bg)
if(ps==1)return bg
if(ps==0)return FG(g)
P(bg,20);return F(bg)||FG(g)}
let I=process.env.MAKEFUN_INPUT_DIR||'/input',O=process.env.MAKEFUN_OUTPUT_DIR||'/output',id,ls,cl,rows,cols,y,x,ix,ce,g,out
let AD=(c,ix)=>Z.push(A(c,ix))
for(id of Rd(I).sort()){ls=Rf(I+'/'+id+'/puzzle.txt','utf8').trim().split('\n')
let[w,h]=ls[0].split(' ').map(Number);W=w;H=h
cl=s=>s.split(' ').map(Number).filter(z=>z)
rows=ls.slice(1,1+H).map(cl);cols=ls.slice(1+H,1+H+W).map(cl)
Z=[]
for(y=0;y<H;y++){ix=new Int32Array(W);for(x=0;x<W;x++)ix[x]=y*W+x;AD(rows[y],ix)}
for(x=0;x<W;x++){ix=new Int32Array(H);for(y=0;y<H;y++)ix[y]=y*W+x;AD(cols[x],ix)}
U=V=Y=null;j=0;u=new Float64Array(Math.max(W,H));v=new Float64Array(Math.max(W,H))
ce=W*H;g=S(ce<=900?20000:8000);out=[]
for(y=0;y<H;y++){let r='';for(x=0;x<W;x++)r+=g[y*W+x]==1?'#':'.';out.push(r)}
Mk(O+'/'+id,{recursive:true});Wf(O+'/'+id+'/solution.txt',out.join('\n')+'\n')}
