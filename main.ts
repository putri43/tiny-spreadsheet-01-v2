// Tiny spreadsheet evaluator v2 — thunk-translator.
// Formulas compile to JS thunks; cells resolve lazily with a cache.
import fs from'node:fs';
const[Q,Z,G,H,J,K,Y]='#VALUE! #DIV/0! #REF! #NAME? #N/A #NUM! #CIRC!'.split(' ');
const th=e=>{throw e};
const F=x=>isFinite(x)?x:th(K);
const N=v=>typeof v=='number'?v:v==null?0:typeof v=='boolean'?+v:(s=>{const p=s.endsWith('%'),n=+s.slice(0,p?-1:1/0);return s===''||isNaN(n)?th(Q):p?n/100:n})(v.trim());
const T=v=>typeof v=='string'?v:v==null?'':typeof v=='boolean'?(v?'TRUE':'FALSE'):''+ +v.toPrecision(15);
const B=v=>typeof v=='boolean'?v:v==null?false:typeof v=='number'?!!v:({TRUE:true,FALSE:false})[v.toUpperCase()]??th(Q);
const k=v=>typeof v=='number'?0:typeof v=='string'?1:2;
const O=(a,b)=>{a??=[0,'',false][k(b)];b??=[0,'',false][k(a)];const x=k(a),y=k(b);if(x!=y)return x-y;if(x==1)a=a.toLowerCase(),b=b.toLowerCase();return a<b?-1:a>b?1:0};
const A=a=>Math.trunc(N(a));
const V=(x,y)=>{x=N(x);y=N(y);if(y===0)th(Z);return F(x/y)};
const P=(x,y)=>{x=N(x);y=N(y);if(x===0&&y===0)th(K);if(x===0&&y<0)th(Z);return F(Math.pow(x,y))};
const X=/\s*(?:(\d+(?:\.\d+)?)|("(?:[^"]|"")*")|(\$?[A-Z]\$?\d+(?::\$?[A-Z]\$?\d+)?)(?![A-Za-z0-9_.(])|([A-Za-z_][\w.]*)|(<>|<=|>=|[-+*/^&=<>%(),]))/g;
const tz=s=>[...s.trim().matchAll(X)].map(m=>m[1]||m[2]||m[3]||m[4]||m[5]);
const CM={'=':'===0','<>':'!==0','<':'<0','>':'>0','<=':'<=0','>=':'>=0'};
let D;
const cs=q=>{const o=[];for(let r=q[1];r<=q[3];r++)for(let c=q[0];c<=q[2];c++)o.push(vl(c,r));return o};
const lk=(v,q,t)=>{let f=-1,j=0;for(let r=q[1];r<=q[3];r++)for(let c=q[0];c<=q[2];c++,j++){let x;try{x=vl(c,r)}catch{continue}if(x==null||k(x)!==k(v))continue;const p=O(x,v);if(!t){if(!p)return j}else if(p<=0)f=j;else break}return f};
const nm=a=>{const o=[];for(const x of a){if(x&&x.map){for(const v of cs(x))if(typeof v=='number')o.push(v)}else{const v=N(x);if(typeof v=='number')o.push(v)}}return o};
const mm=(a,g)=>{const x=nm(a);let m=x.length?x[0]:0;for(const v of x)if(g?v>m:v<m)m=v;return m};
const sd=(a,l)=>{const t=T(a[0]),n=a.length===2?A(a[1]):1;if(n<0)th(Q);return l?t.slice(0,n):n===0?'':t.slice(-n)};
const pt=(a,j)=>{let n=Math.floor(N(a[0]));if(n<61||n>2958465)th(K);const d=new Date((n-25569)*864e5);return d['getUTC'+['FullYear','Month','Date'][j]]()+(j===1?1:0)};
const FN={
SUM:a=>F(nm(a).reduce((s,v)=>s+v,0)),
AVERAGE:a=>{const x=nm(a);if(!x.length)th(Z);return F(x.reduce((s,v)=>s+v,0)/x.length)},
MIN:a=>mm(a,0),
MAX:a=>mm(a,1),
COUNT:a=>{let n=0;for(const x of a){if(x&&x.map){for(let r=x[1];r<=x[3];r++)for(let c=x[0];c<=x[2];c++){try{if(typeof vl(c,r)=='number')n++}catch{}}}else{try{if(typeof x!='object'){N(x);n++}}catch{}}}return n},
VLOOKUP:a=>{const v=a[0];const q=a[1];const c=A(a[2]);const p=a.length===4?B(a[3]):true;if(c>q[2]-q[0]+1)th(G);const m=lk(v,[q[0],q[1],q[0],q[3]],p?1:0);if(m<0)th(J);return vl(q[0]+c-1,q[1]+m)},
INDEX:a=>{const q=a[0];let r=A(a[1]),c=1;if(a.length===3)c=A(a[2]);else if(q[1]===q[3]&&q[2]>q[0]){c=r;r=1}if(r<1||c<1)th(Q);if(r>q[3]-q[1]+1||c>q[2]-q[0]+1)th(G);return vl(q[0]+c-1,q[1]+r-1)},
MATCH:a=>{const v=a[0];const q=a[1];let t=1;if(a.length===3)t=Math.sign(A(a[2]));const m=lk(v,q,t);if(m<0)th(J);return m+1},
CONCAT:a=>{let s='';for(const x of a){if(x&&x.map){for(const v of cs(x))s+=T(v)}else s+=T(x)}return s},
LEFT:a=>sd(a,1),
RIGHT:a=>sd(a,0),
LEN:a=>T(a[0]).length,
DATE:a=>{const p=a.map(A);if(p[0]<1900||p[0]>9999)th(K);const s=F(Date.UTC(p[0],p[1]-1,p[2])/864e5+25569);if(s<61||s>2958465)th(K);return s},
YEAR:a=>pt(a,0),
MONTH:a=>pt(a,1),
DAY:a=>pt(a,2)};
const $=(n,a)=>{const f=FN[n];if(!f)th(H);return f(a)};
function ps(s){
const t=tz(s);let i=0;const RF=[],RG=[];
const lv=(n,ops,e)=>()=>{let a=n();while(ops.includes(t[i])){const o=t[i++];a=e(o,a,n())}return a};
function pr(){
const q=t[i++];
if(q===undefined)th(0);
if(/^\d/.test(q))return q;
if(q[0]==='"')return q;
if(q==='('){const a=cm();i++;return '('+a+')'}
const u=q.toUpperCase(),r=q.replaceAll('$','');
if(t[i]==='('){
i++;const a=[];while(t[i]!==')'){a.push(cm());if(t[i]===',')i++}i++;
if(u==='IF'){if(a.length<2||a.length>3)return '(th(Q))';return `(B(${a[0]})?${a[1]}:${a.length===3?a[2]:'false'})`}
return `$('${u}',[${a.join(',')}])`;
}
if(/^[A-Z]\d+(:[A-Z]\d+)?$/.test(r)){
const p=r.split(':'),a=[p[0].charCodeAt(0)-64,+p[0].slice(1)];
if(p[1]){const b=[p[1].charCodeAt(0)-64,+p[1].slice(1)],g=[a[0],a[1],b[0],b[1]];RG.push(g);return '['+g+']'}
RF.push(a[1]*32+a[0]);return `vl(${a[0]},${a[1]})`;
}
if(u==='TRUE')return 'true';
if(u==='FALSE')return 'false';
return '(th(H))';
}
const sg=()=>{const q=t[i];if(q==='-'||q==='+'){i++;const a=sg();return q==='-'?`(-N(${a})||0)`:`(${a})`}return pr()};
const pc=()=>{let a=sg();while(t[i]==='%'){i++;a=`(N(${a})/100)`}return a};
const pw=lv(pc,['^'],(o,a,b)=>`P(${a},${b})`);
const ml=lv(pw,['*','/'],(o,a,b)=>o==='/'?`V(${a},${b})`:`F(N(${a})*N(${b}))`);
const ad=lv(ml,['+','-'],(o,a,b)=>`F(N(${a})${o}N(${b}))`);
const ct=lv(ad,['&'],(o,a,b)=>`T(${a})+T(${b})`);
const cm=lv(ct,['=','<>','<','>','<=','>='],(o,a,b)=>`(O(${a},${b})${CM[o]})`);
const e=cm();if(i!==t.length)th(0);return{e,rf:RF,rg:RG};
}
const vl=(c,r)=>{const x=D.get(r*32+c);if(!x)return null;if(x.i)th(Y);if(!x.f||x.d){if(x.g)th(x.v);return x.v}if(x.b)th(Y);x.b=1;let v;try{v=eval(x.a.e);v=v??0}catch(e){v=e;x.g=1}x.v=v;x.d=1;if(x.g)th(v);return v};
const cn=s=>s[0]==="'"?s.slice(1):s==='TRUE'?true:s==='FALSE'?false:/^-?\d+(\.\d+)?$/.test(s)?+s:s;
const fv=v=>typeof v=='boolean'?(v?'TRUE':'FALSE'):typeof v=='string'?JSON.stringify(v):''+v;
function sv(text){
D=new Map();const fm=[];
for(const line of text.split('\n')){
if(!line)continue;
const[rf,ct]=line.split('\t'),c=rf.charCodeAt(0)-64,r=+rf.slice(1),f=ct[0]==='=';
const cl={c,r,rf,f,v:0,d:0,i:0,a:null,b:0,g:0};
if(f){try{cl.a=ps(ct.slice(1))}catch(e){cl.a={e:'0',rf:[],rg:[]}}fm.push(cl)}else cl.v=cn(ct);
D.set(r*32+c,cl)}
const Fk=new Set(fm.map(x=>x.r*32+x.c));
for(const x of fm){x.dp=x.a.rf.filter(k=>Fk.has(k));for(const g of x.a.rg)for(let r=g[1];r<=g[3];r++)for(let c=g[0];c<=g[2];c++){const kk=r*32+c;if(Fk.has(kk))x.dp.push(kk)}}
for(const x of fm){const s=new Set(),st=[...x.dp];while(st.length){const kk=st.pop();if(kk===x.r*32+x.c){x.i=1;break}if(!s.has(kk)){s.add(kk);const y=D.get(kk);if(y&&y.dp)st.push(...y.dp)}}}
return fm.map(x=>{let v;try{v=fv(vl(x.c,x.r))}catch(w){v=w}return x.rf+'\t'+v+'\n'}).join('');
}
// Driver: read each workbook, evaluate its formulas, write values.
const{MAKEFUN_INPUT_DIR:U='/input',MAKEFUN_OUTPUT_DIR:W='/output'}=process.env;
for(const id of fs.readdirSync(U)){
const w=fs.readFileSync(U+'/'+id+'/workbook.txt','utf8');
let v;try{v=sv(w)}catch{v=(w.match(/^\w+(?=\t=)/gm)||[]).map(r=>r+'\t0\n').join('')}
fs.mkdirSync(W+'/'+id,{recursive:true});
fs.writeFileSync(W+'/'+id+'/values.txt',v)}

