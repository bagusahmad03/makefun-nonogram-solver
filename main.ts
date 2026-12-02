import{mkdirSync as M,readdirSync as R,readFileSync as F,writeFileSync as Y}from'node:fs';import{join as J}from'node:path';
let e=process.env,I=e.MAKEFUN_INPUT_DIR??'/input',O=e.MAKEFUN_OUTPUT_DIR??'/output',K=n=>new Int32Array(n),G=n=>new Int8Array(n),H=n=>new Float64Array(n),X=Math,
P=t=>{let L=t.split('\n'),[w,h]=L[0].split(' ').map(Number),k=s=>s.split(/\s+/).map(Number).filter(x=>x),r=[],c=[];for(let i=h;i--;)r[i]=k(L[i+1]||'0');for(let i=w;i--;)c[i]=k(L[h+i+1]||'0');return{w,h,r,c}},
A=c=>{let m=c.length,o=[0];for(let b=0;b<m;b++)o.push(o[b]+c[b]+1);let e=o[m],n=e+1,f=K(n).fill(-1),E=K(n).fill(-1);for(let b=0;b<m;b++)for(let r=c[b]+1;r--;){let s=o[b]+r;r<c[b]&&(f[s]=s+1);!r?E[s]=s:r==c[b]&&(E[s]=o[b+1])}E[e]=e;let p=[],q=[];for(let s=n;s--;){p[s]=[];q[s]=[];f[s]>=0&&p[f[s]].push(s);E[s]>=0&&q[E[s]].push(s)}return[n,f,E,e,p.map(K),q.map(K)]},
FS=K(33024),BS=K(33024),AA=K(256),AB=K(256),LC=K(129),LA=[...Array(129)].map(_=>K(256)),ID=0,
S=(a,c,n,o)=>{let[z,f,E,e,pF,pE]=a,id=++ID,nx,nxt,nc,bc,bs,g=t=>{if(t>=0&&FS[nx+t]!=id){FS[nx+t]=id;nxt[nc++]=t}},h=ps=>{for(let s of ps)BS[bs+s]!=id&&(BS[bs+s]=id,AB[nc++]=s)};
LA[0][0]=0;LC[0]=1;FS[0]=id;
for(let i=0;i<n;i++){let cl=c[i],cur=LA[i],cnt=LC[i];nx=(i+1)*z;nxt=LA[i+1];nc=0;for(let k=0;k<cnt;k++){let s=cur[k];cl!=1&&g(E[s]);cl!=2&&g(f[s])}LC[i+1]=nc;if(!nc)return 0}
bc=0;for(let s=0;s<z;s++)if(s>=e-1&&FS[n*z+s]==id){BS[n*z+s]=id;AA[bc++]=s}
if(!bc)return 0;
o.set(c);
for(let i=n;i--;){if(!c[i]){let cF=0,cE=0,cur=LA[i],cnt=LC[i];nx=(i+1)*z;for(let k=0;k<cnt;k++){let s=cur[k];E[s]>=0&&BS[nx+E[s]]==id&&(cE=1);f[s]>=0&&BS[nx+f[s]]==id&&(cF=1);if(cF&&cE)break}if(!cF&&!cE)return 0;cF&&!cE&&(o[i]=1);cE&&!cF&&(o[i]=2)}
let cl=c[i];bs=i*z;nc=0;for(let k=0;k<bc;k++){let t=AA[k];cl!=1&&h(pE[t]);cl!=2&&h(pF[t])}[AA,AB]=[AB,AA];bc=nc;if(!bc)return 0}
return 1},
B=(a,c,u,n)=>{let[z,f,E,e]=a,fw=H((n+1)*z),bw=H((n+1)*z),wf=H(n),we=H(n),o=H(n),nm=(v,q)=>{let sm=0;for(let s=0;s<z;s++)sm+=v[q+s];if(!sm)return 0;for(let s=0;s<z;s++)v[q+s]/=sm;return 1};
for(let i=0;i<n;i++)if(c[i]==1)wf[i]=1;else if(c[i]==2)we[i]=1;else{wf[i]=X.exp(X.max(-25,X.min(25,u[i])));we[i]=1}
fw[0]=1;
for(let i=0;i<n;i++){let bs=i*z,nx=(i+1)*z;for(let s=0;s<z;s++){let v=fw[bs+s];if(v){we[i]>0&&E[s]>=0&&(fw[nx+E[s]]+=v*we[i]);wf[i]>0&&f[s]>=0&&(fw[nx+f[s]]+=v*wf[i])}}if(!nm(fw,nx))return null}
for(let s=0;s<z;s++)s>=e-1&&(bw[n*z+s]=1);
for(let i=n;i--;){let bs=i*z,nx=(i+1)*z;for(let s=0;s<z;s++){let v=0;we[i]>0&&E[s]>=0&&(v+=we[i]*bw[nx+E[s]]);wf[i]>0&&f[s]>=0&&(v+=wf[i]*bw[nx+f[s]]);bw[bs+s]=v}if(!nm(bw,bs))return null}
for(let i=0;i<n;i++){if(c[i]){o[i]=c[i]==1?25:-25;continue}let bs=i*z,nx=(i+1)*z,pf=0,pe=0;for(let s=0;s<z;s++){let v=fw[bs+s];if(v){E[s]>=0&&(pe+=v*we[i]*bw[nx+E[s]]);f[s]>=0&&(pf+=v*wf[i]*bw[nx+f[s]])}}if(!pf&&!pe)return null;o[i]=!pf?-25:!pe?25:X.log(pf/pe)}
return o},
V=(p,b)=>{let{w,h}=p,k=0,gl=w*h,a=[...p.r,...p.c].map(A),bs,st,
L=(g,l,B)=>{bs=l<h?l*w:l-h;st=l<h?1:w;let n=l<h?w:h;for(let i=0;i<n;i++)B[i]=g[bs+i*st];return n},
P=(g,sd)=>{let Q=G(h+w),q=[],buf=G(gl),o=G(gl);for(let l of sd)Q[l]||(Q[l]=1,q.push(l));while(q.length){if(k>=b)return 0;let l=q.pop();Q[l]=0;k++;let n=L(g,l,buf);if(!S(a[l],buf,n,o))return 0;for(let i=0;i<n;i++){let ps=bs+i*st;if(o[i]!=g[ps]){g[ps]=o[i];let cr=l<h?h+i:i;Q[cr]||(Q[cr]=1,q.push(cr))}}}return 1},
C=g=>{let c=0;for(let v of g)v||c++;return c},
W=(g,lo,ct)=>{let buf=G(gl),u=H(gl),md=0;for(let l=0;l<h+w;l++){if(k>=b)return-1;k++;let n=L(g,l,buf),cl=ct[l];for(let i=0;i<n;i++)u[i]=lo[bs+i*st]-cl[i];let m=B(a[l],buf,u,n);if(!m)return-1;for(let i=0;i<n;i++){let ps=bs+i*st;if(g[ps])continue;let nc=m[i]-u[i],dm=cl[i]+.6*(nc-cl[i]),d=X.abs(dm-cl[i]);d>md&&(md=d);lo[ps]+=dm-cl[i];cl[i]=dm}}return md},
D=(g,lo,ct)=>{let unk=C(g);if(!unk)return g;if(k>=b)return null;
let tr=(i,v)=>{let g2=G(g);g2[i]=v;return P(g2,[i/w|0,h+i%w])?C(g)-C(g2):-1},br=(i,v)=>{let g2=G(g);g2[i]=v;return P(g2,[i/w|0,h+i%w])?D(g2,H(lo),ct.map(H)):null};
if(unk<=500){for(;;){let u2=C(g);if(!u2)return g;if(k>=b)return null;let fx=[],bc=-1,bs2=-1;
for(let i=0;i<gl;i++){if(g[i])continue;if(k>=b)return null;let cn=-1,gn=[];
for(let v of[1,2]){let t=tr(i,v);gn.push(t);if(t<0){cn=v;break}}
if(cn>=0)fx.push([i,3-cn]);else{let sc=gn[0]*gn[1]+gn[0]+gn[1];sc>bs2&&(bs2=sc,bc=i)}}
if(fx.length){let sd=[];for(let[i,v]of fx){if(g[i]&&g[i]!=v)return null;g[i]=v;sd.push(i/w|0,h+i%w)}if(!P(g,sd))return null;continue}
if(bc<0)return g;for(let v of[1,2]){let rs=br(bc,v);if(rs)return rs;if(k>=b)return null}return null}}
for(let s=12;s--;){let d=W(g,lo,ct);if(d<0)return null;if(d<.05)break}
if(!C(g))return g;
for(let T of[25,40,60,100]){if(k>=b)return null;let sd=[],cl=[];for(let i=0;i<gl;i++){if(g[i])continue;lo[i]>=T?cl.push([i,1]):lo[i]<=-T&&cl.push([i,2])}if(!cl.length)continue;let g2=G(g);for(let[i,v]of cl){g2[i]=v;sd.push(i/w|0,h+i%w)}if(P(g2,sd)){let rs=D(g2,H(lo),ct.map(H));if(rs)return rs;break}if(k>=b)return null}
let cell=-1,bst=-1;for(let i=0;i<gl;i++){if(g[i])continue;let s=X.abs(lo[i]);s>bst&&(bst=s,cell=i)}
if(cell<0)return g;for(let v of lo[cell]>=0?[1,2]:[2,1]){let rs=br(cell,v);if(rs)return rs;if(k>=b)return null}
return null},
s=()=>{try{let g=G(gl),lo=H(gl),ct=[];if(!P(g,Array(h+w).keys()))return g;for(let l=0;l<h+w;l++)ct.push(H(l<h?w:h));return D(g,lo,ct)??g}finally{s.k=k}};
return s},
T=(g,w)=>{let s='';for(let i=0;i<g.length;i++)s+=(g[i]==1?'#':'.')+((i+1)%w?'':'\n');return s},
ids=R(I).sort(),od=ids.map(id=>{let p=P(F(J(I,id,'puzzle.txt'),'utf8'));return{id,p,a:p.w*p.h}}).sort((x,y)=>x.a-y.a),rw=12e5,ra=od.reduce((s,x)=>s+x.a,0);
for(let{id,p,a}of od){let bg=X.max(2e4,X.floor(rw*a/X.max(1,ra))),sv=V(p,bg),tx;try{tx=T(sv(),p.w)}catch{tx=T(G(a),p.w)}M(J(O,id),{recursive:true});Y(J(O,id,'solution.txt'),tx);rw-=X.min(sv.k,bg);ra-=a;rw<2e4&&(rw=2e4)}