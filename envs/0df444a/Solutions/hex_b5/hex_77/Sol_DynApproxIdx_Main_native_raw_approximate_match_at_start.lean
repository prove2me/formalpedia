-- Prove2me | solution 1 for DynApproxIdx.Main.native_raw_approximate_match_at_start
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T17:41:17.529259+00:00
-- url     : https://prove2.me/submissions/50b959ea-095d-4eca-b042-820c1dd04cc5

import Definitions.hex_e6.hex_a9.Def_DynApproxIdx_Main_NativeRawApproximateStart
import Theorems.hex_b9.hex_16.Thm_DynApproxIdx_Main_native_bounded_approximate_match_path
import Theorems.hex_93.hex_ca.Thm_DynApproxIdx_Main_native_raw_approximate_match_path
import Theorems.hex_22.hex_ef.Thm_DynApproxIdx_Main_native_command_link
open DynBrooks DynApproxIdx.Main DynApproxIdx.Main.NativeRawApproximateStart
open DynApproxIdx.Main.NativeApproximatePath (Job path paths reads)
open DynApproxIdx.Main.NativeApproximateStart (save power powerLoop reset restore record get put addr stores)
open DynApproxIdx.Main.NativePersistentLCE DynApproxIdx.Main.NativeLiteralSliceEqual DynApproxIdx.Main.NativeFragmentSplit
open DynApproxIdx.Main.NativeFragmentEndpoint DynApproxIdx.Main.NativeContextRead DynApproxIdx.Main.NativeParseInfo
open DynApproxIdx.Main.NativeNumericFormation DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.RangeTree.RAM.Expr (reg)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

private abbrev Plan := List (ℕ×Expr×ℕ)
private def committed : Plan → NatState → NatState
  | [],s=>s
  | (r,_,v)::ps,s=>committed ps (s.put r v)
private def accepted (R:ℕ) : Plan → NatState → Prop
  | [],_=>True
  | (r,e,v)::ps,s=>e.eval s.mem=v ∧ e.small R s.mem ∧ accepted R ps (s.put r v)
private def cmdPlan (a:Plan) := assigns (a.map (fun v=>(v.1,v.2.1)))
private theorem planEval {R} (a:Plan) (s:NatState) (ok:accepted R a s) :
    BEval R (cmdPlan a) s a.length (committed a s) := by
  induction a generalizing s with
  | nil=>exact .skip _
  | cons h t ih=>
    obtain ⟨r,e,x⟩:=h;obtain ⟨eq,b,next⟩:=ok
    have fst:BEval R (.set r e) s 1 (s.put r x):=by rw [←eq];exact .set b
    change BEval R (.seq (.set r e) (cmdPlan t)) s (t.length+1) (committed t (s.put r x))
    rw [Nat.add_comm];exact Executes.seq fst (ih _ next)
private theorem planFrame (a:Plan) (s:NatState) : let u:=committed a s
    u.input=s.input ∧ u.output=s.output ∧ ∀j,(∀k∈a,j≠k.1) → u.mem j=s.mem j:=by
  induction a generalizing s with
  | nil=>exact ⟨rfl,rfl,fun _ _=>rfl⟩
  | cons h t ih=>
    obtain ⟨r,e,x⟩:=h;obtain ⟨ip,ot,keep⟩:=ih (s.put r x)
    refine ⟨ip,ot,?_⟩;intro j nj
    apply (keep j (fun k h=>nj _ (by simp [h]))).trans
    have diff:j≠r:=nj (r,e,x) (List.mem_cons_self ..)
    simp [NatState.put,Function.update_of_ne diff]


private structure Frame (K:Finset ℕ) (q:ℕ) (s d:NatState) : Prop where
  inp:d.input=s.input
  out:d.output=s.output
  mem:∀j,j∉K → (j<q+10 ∨ q+19≤j) → d.mem j=s.mem j
private theorem Frame.refl {K q} (s:NatState):Frame K q s s:=⟨rfl,rfl,fun _ _ _=>rfl⟩
private theorem Frame.trans {K q s v d} (a:Frame K q s v) (b:Frame K q v d):Frame K q s d:=
  ⟨b.inp.trans a.inp,b.out.trans a.out,fun j nr rg=>(b.mem j nr rg).trans (a.mem j nr rg)⟩
private theorem Frame.widen {I K q s d} (a:Frame I q s d) (sub:I⊆K):Frame K q s d:=
  ⟨a.inp,a.out,fun j nr rg=>a.mem j (fun h=>nr (sub h)) rg⟩
private theorem Frame.reg {I q s d} (f:Frame I q s d) (ql:128≤q) (j:ℕ) (small:j<64) (nr:j∉I):d.mem j=s.mem j:=
  f.mem j nr (Or.inl (by omega))
private theorem Frame.heap {I q s d} (f:Frame I q s d) (j:ℕ) (rng:∀a∈I,a<64) (lo:128≤j) (hi:j<q):d.mem j=s.mem j:=
  f.mem j (fun h=>by have :=rng j h;omega) (Or.inl (by omega))

private theorem planChanges {I q} (a:Plan) (s:NatState) (keys:∀k∈a,k.1∈I) : Frame I q s (committed a s):=by
  obtain ⟨ip,ot,keep⟩:=planFrame a s
  exact ⟨ip,ot,fun j nj _=>keep j (fun k inc eq=>nj (eq ▸ keys k inc))⟩
private theorem smallPath (i:ℕ) (h:i∈NativeRawApproximatePath.scratch):i<64:=by
  simp [NativeRawApproximatePath.scratch] at h;omega
private theorem regFrame {I q} (s:NatState) (r v:ℕ) (mem:r∈I):Frame I q s (s.put r v):=by
  refine ⟨rfl,rfl,?_⟩;intro j no _
  have ne:j≠r:=fun eq=>no (eq ▸ mem)
  simp [NatState.put,Function.update_of_ne ne]
private def Value (R:ℕ) (s:NatState) (e:Expr) (x:ℕ):Prop:=e.eval s.mem=x ∧ e.small R s.mem
private theorem vr {R} (s:NatState) (r:ℕ) {x:ℕ} (small:r<64) (eq:s.mem r=x) (ok:x<R):Value R s (reg r) x:=
  ⟨eq,Or.inl small,eq ▸ ok⟩
private theorem vlit {R} (s:NatState) (v:ℕ) (small:v<R):Value R s (.lit v) v:=⟨rfl,small⟩

private structure Effect (q:ℕ) (s d:NatState) : Prop where
  inp:d.input=s.input
  out:d.output=s.output
  mem:∀j,j∉NativeRawApproximatePath.scratch → (j<q+10 ∨ q+28≤j) → d.mem j=s.mem j
private theorem effRefl {q} (s:NatState):Effect q s s:=⟨rfl,rfl,fun _ _ _=>rfl⟩
private theorem Effect.join {q s u d} (a:Effect q s u) (b:Effect q u d):Effect q s d:=
  ⟨b.inp.trans a.inp,b.out.trans a.out,fun j nj range=>(b.mem j nj range).trans (a.mem j nj range)⟩
private theorem promoted {q s d} (f:Frame NativeRawApproximatePath.scratch q s d):Effect q s d:=
  ⟨f.inp,f.out,fun j nj range=>f.mem j nj (by omega)⟩
private theorem Effect.heap {q s d} (f:Effect q s d) (j:ℕ) (lo:128≤j) (hi:j<q):d.mem j=s.mem j:=
  f.mem j (fun h=>by have :=smallPath j h;omega) (Or.inl (by omega))
private theorem Effect.reg {q s d} (f:Effect q s d) (low:128≤q) (j:ℕ) (small:j<64) (nr:j∉NativeRawApproximatePath.scratch):d.mem j=s.mem j:=
  f.mem j nr (Or.inl (by omega))

private theorem holdAnchor {R tmp a b xs ys edit s d} (ql:128≤tmp)
    (f:Effect tmp s d) (base:Ready R tmp a b xs ys edit s) : Ready R tmp a b xs ys edit d := by
  refine ⟨⟨(f.reg ql 16 (by decide) (by decide)).trans base.first,
    (f.reg ql 17 (by decide) (by decide)).trans base.second,
    (f.reg ql 31 (by decide) (by decide)).trans base.canEdit,
    base.firstLow,base.secondLow,base.firstHigh,base.secondHigh,base.lettersA,base.lettersB,?_,?_⟩,
    (f.reg ql 37 (by decide) (by decide)).trans base.temp⟩
  · intro j bound
    exact (f.heap (a+j) (by have := base.firstLow;omega) (by have := base.firstHigh;omega)).trans (base.wordsA j bound)
  · intro j bound
    exact (f.heap (b+j) (by have := base.secondLow;omega) (by have := base.secondHigh;omega)).trans (base.wordsB j bound)

private def hmem (q:ℕ):Plan→NatState→NatState
  | [],s=>s
  | (r,_,v)::ps,s=>hmem q ps (s.put (q+r) v)
private def hOK (R q:ℕ):Plan→NatState→Prop
  | [],_=>True
  | (r,e,v)::ps,s=>e.eval s.mem=v ∧ e.small R s.mem ∧ hOK R q ps (s.put (q+r) v)
private def hcmd (pl:Plan):=stores (pl.map (fun v=>(v.1,v.2.1)))
private theorem hRun {R q} (pl:Plan) (s:NatState) (low:128≤q) (cap:q+28<R) (tmp:s.mem 37=q) (bounds:∀v∈pl,20≤v.1 ∧ v.1<28) (ok:hOK R q pl s):
    BEval R (hcmd pl) s pl.length (hmem q pl s) ∧ Effect q s (hmem q pl s) ∧
    ∀j,(∀k∈pl,j≠q+k.1) → (hmem q pl s).mem j=s.mem j:=by
  induction pl generalizing s with
  | nil=>exact ⟨.skip _,effRefl _,fun _ _=>rfl⟩
  | cons h pl ih=>
    obtain ⟨r,e,x⟩:=h;obtain ⟨lo,hi⟩:=bounds (r,e,x) (List.mem_cons_self ..)
    change 20≤r at lo;change r<28 at hi
    have ad:(addr r).eval s.mem=q+r:=by change s.mem 37+r=q+r;rw [tmp]
    have sm:(addr r).small R s.mem:=⟨(vr s 37 (by decide) tmp (by omega:q<R)).2,by change r<R;omega⟩
    obtain ⟨eq,b,rest⟩:=ok
    have putx:BEval R (NativeApproximateStart.put r e) s 1 (s.put (q+r) x):=by
      rw [←ad,←eq];exact .store sm (Or.inr (by rw [ad];omega)) b
    have first:Effect q s (s.put (q+r) x):=by
      refine ⟨rfl,rfl,?_⟩;intro j _ rg;have ne:j≠q+r:=by omega
      simp [NatState.put,Function.update_of_ne ne]
    obtain ⟨run,eff,keep⟩:=ih (s.put (q+r) x) (by simp [NatState.put,Function.update_of_ne (by omega:37≠q+r),tmp])
      (fun v hv=>bounds v (List.mem_cons_of_mem _ hv)) rest
    refine ⟨?_,first.join eff,?_⟩
    · change BEval R (.seq (NativeApproximateStart.put r e) (hcmd pl)) s (pl.length+1) _;rw [Nat.add_comm];exact .seq putx run
    · intro j nr;apply (keep j (fun k h=>nr k (List.mem_cons_of_mem _ h))).trans
      have ne:j≠q+r:=nr (r,e,x) (List.mem_cons_self ..)
      simp [NatState.put,Function.update_of_ne ne]

@[local simp] private theorem eget (k:ℕ) (m:ℕ→ℕ):(get k).eval m=m (m 37+k):=rfl
@[local simp] private theorem sget (k R:ℕ) (m:ℕ→ℕ):(get k).small R m ↔ ((Outside 64 37 ∧ m 37<R) ∧ k<R) ∧ Outside 64 (m 37+k) ∧ m (m 37+k)<R:=Iff.rfl
private theorem valWord {R q} (s:NatState) (k x:ℕ) (low:128≤q) (cap:q+28<R) (hi:k<28) (tmp:s.mem 37=q) (atX:s.mem (q+k)=x) (fit:x<R):
    Value R s (get k) x:=by rw [Value,eget,sget,tmp,atX];exact ⟨rfl,⟨⟨Or.inl (by decide),by omega⟩,by omega⟩,Or.inr (by omega),fit⟩
private theorem hold {q s d} (f:Frame NativeRawApproximatePath.scratch q s d) (low:128≤q) (j:ℕ) (start:20≤j):
    d.mem (q+j)=s.mem (q+j):=f.mem _ (fun h=>by have :=smallPath _ h;omega) (Or.inr (by omega))

private structure Saved (q p t m n k:ℕ) (s:NatState) : Prop where
  left:s.mem (q+20)=p
  right:s.mem (q+21)=t
  pattern:s.mem (q+22)=m
  text:s.mem (q+23)=n
  credit:s.mem (q+24)=k
private structure Count (q i total flag:ℕ) (s:NatState) : Prop where
  index:s.mem (q+25)=i
  limit:s.mem (q+26)=total
  found:s.mem (q+27)=flag
private theorem savedFrame {q p t m n k s d} (low:128≤q) (f:Frame NativeRawApproximatePath.scratch q s d) (old:Saved q p t m n k s):Saved q p t m n k d:=
  ⟨(hold f low 20 (by decide)).trans old.left,(hold f low 21 (by decide)).trans old.right,(hold f low 22 (by decide)).trans old.pattern,
   (hold f low 23 (by decide)).trans old.text,(hold f low 24 (by decide)).trans old.credit⟩
private theorem countFrame {q idx total flag s d} (low:128≤q) (f:Frame NativeRawApproximatePath.scratch q s d) (old:Count q idx total flag s):Count q idx total flag d:=
  ⟨(hold f low 25 (by decide)).trans old.index,(hold f low 26 (by decide)).trans old.limit,(hold f low 27 (by decide)).trans old.found⟩

private def savePlan (p q m n k:ℕ):Plan:=[(20,reg 19,p),(21,reg 20,q),(22,reg 62,m),(23,reg 63,n),(24,reg 60,k)]
private def toPlan (p q m n k i:ℕ):Plan:=[(19,get 20,p),(20,get 21,q),(62,get 22,m),(63,get 23,n),(60,get 24,k),(61,get 25,i)]
private theorem memoize {R q p t m n k z:ℕ} (s:NatState) (low:128≤q) (cap:q+28<R) (tmp:s.mem 37=q) (job:Job s p t m n k z) (pfit:p<R) (tfit:t<R) (mfit:m<R) (nfit:n<R) (kfit:k<R):
    let u:=hmem q (savePlan p t m n k) s
    BEval R save s 5 u ∧ Saved q p t m n k u ∧ Effect q s u ∧ u.mem 60=k:=by
  intro u
  let pl:=savePlan p t m n k
  have lower (f:ℕ→ℕ) (v o j:ℕ) (h:j<64):Function.update f (q+o) v j=f j:=Function.update_of_ne (by omega:j≠q+o) v f
  have limits:∀v∈pl,20≤v.1 ∧ v.1<28:=by intro v h;simp [pl,savePlan] at h;rcases h with rfl|rfl|rfl|rfl|rfl <;>dsimp only <;>decide
  obtain ⟨go,frame,keep⟩:=hRun pl s low cap tmp limits (by
    obtain ⟨a,b,c,d,e,_⟩:=job
    simp [pl,savePlan,hOK,NatState.put,Expr.eval,Expr.small,Outside,lower,a,b,c,d,e,pfit,tfit,mfit,nfit,kfit])
  refine ⟨go,?_,frame,(keep 60 (fun v _=>by omega)).trans job.credit⟩
  constructor <;>simp [u,hmem,savePlan,NatState.put]
private theorem restored {R q p t m n k i total flag:ℕ} (s:NatState) (low:128≤q) (cap:q+28<R) (tmp:s.mem 37=q)
    (ss:Saved q p t m n k s) (co:Count q i total flag s) (pfit:p<R) (tfit:t<R) (mfit:m<R) (nfit:n<R) (kfit:k<R) (ifit:i<R):
    let u:=committed (toPlan p t m n k i) s
    BEval R restore s 6 u ∧ Job u p t m n k i ∧ Frame NativeRawApproximatePath.scratch q s u:=by
  intro u;let pl:=toPlan p t m n k i
  have large (j r:ℕ) (hr:r<64):q+j≠r:=by omega
  have big (a:ℕ):128≤q+a:=by omega
  refine ⟨planEval pl s ?_,?_,planChanges pl s ?_⟩
  · obtain ⟨al,ar,am,an,ak⟩:=ss
    simp [pl,toPlan,accepted,NatState.put,Outside,tmp,Function.update_of_ne,large,big,al,ar,am,an,ak,co.index,pfit,tfit,mfit,nfit,kfit,ifit]
    all_goals omega
  · constructor <;>simp [u,toPlan,committed,NatState.put]
  · intro l h;simp [pl,toPlan] at h;rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;>dsimp only <;>decide

private theorem powLoop {R q} (k acc:ℕ) (s:NatState) (big:3<R) (kf:k<R) (fit:acc*3^k<R) (start:s.mem 6=acc) (count:s.mem 61=k):
    ∃ (d:NatState),BEval R powerLoop s (3*k+1) d ∧ d.mem 6=acc*3^k ∧ Frame NativeRawApproximatePath.scratch q s d:=by
  induction k generalizing acc s with
  | zero=>
    have no:BEval R powerLoop s 1 s:=.stop ⟨by change 0<R;omega,⟨Or.inl (by decide),count ▸ kf⟩⟩ (by change s.mem 61≤0;omega)
    exact ⟨s,no,by simpa using start,Frame.refl _⟩
  | succ k ih=>
    have positive:1≤3^(k+1):=Nat.one_le_pow _ _ (by decide)
    have af:acc<R:=lt_of_le_of_lt (by simpa using Nat.mul_le_mul_left acc positive) fit
    let pl:Plan:=[(6,reg 6*3,acc*3),(61,reg 61-1,k)]
    let u:=committed pl s
    have mov:BEval R (assigns [(6,reg 6*3),(61,reg 61-1)]) s 2 u:=planEval pl s (by
      dsimp only [pl,accepted,HMul.hMul,Mul.mul,HSub.hSub,Sub.sub]
      simp [Expr.small,Expr.eval,NatState.put,Op.nat,Outside,count,start,big,af,kf]
      omega)
    have frame:Frame NativeRawApproximatePath.scratch q s u:=planChanges pl s (by intro j h;simp [pl] at h;rcases h with rfl|rfl <;>dsimp only <;>decide)
    have prod:acc*3*3^k=acc*3^(k+1):=by ring
    obtain ⟨d,more,ok,last⟩:=ih (acc*3) u (by omega) (by rwa [prod]) (by simp [u,pl,committed,NatState.put]) (by simp [u,pl,committed,NatState.put])
    have go:BEval R powerLoop s (1+2+(3*k+1)) d:=.more ⟨by change 0<R;omega,⟨Or.inl (by decide),count ▸ kf⟩⟩
      (by change 0<s.mem 61;omega) mov more
    exact ⟨d,by convert go using 1;omega,ok.trans prod,frame.trans last⟩
private theorem nativePower {R q k edit} (s:NatState) (big:3<R) (kf:k<R) (fit:paths edit k<R) (count:s.mem 60=k) (flag:s.mem 31=(if edit then 1 else 0)):
    ∃i d,i≤3*k+4 ∧ BEval R power s i d ∧ d.mem 6=paths edit k ∧ Frame NativeRawApproximatePath.scratch q s d:=by
  let pl:Plan:=[(6,1,1),(61,reg 60,k)]
  let u:=committed pl s
  have pre:BEval R (assigns [(6,1),(61,reg 60)]) s 2 u:=planEval pl s (by simp [pl,accepted,Expr.small,Expr.eval,NatState.put,Outside,count,kf];omega)
  have f:Frame NativeRawApproximatePath.scratch q s u:=planChanges pl s (by intro j h;simp [pl] at h;rcases h with rfl|rfl <;>dsimp only <;>decide)
  have mode:u.mem 31=(if edit then 1 else 0):=by simp [u,pl,committed,NatState.put,flag]
  have st:u.mem 6=1:=by simp [u,pl,committed,NatState.put]
  have nt:u.mem 61=k:=by simp [u,pl,committed,NatState.put]
  have test:(0:Expr).small R u.mem ∧ (reg 31).small R u.mem:=⟨by change 0<R;omega,⟨Or.inl (by decide),by rw [mode];split <;>omega⟩⟩
  cases edit
  · have go:BEval R (.ifLt 0 (reg 31) powerLoop .skip) u 1 u:=.no test (by change u.mem 31≤0;exact Nat.le_of_eq mode) (.skip _)
    exact ⟨3,u,by omega,.seq pre go,st,f⟩
  · obtain ⟨d,rest,done,last⟩:=powLoop (q:=q) k 1 u big kf (by simpa [paths] using fit) st nt
    have go:BEval R (.ifLt 0 (reg 31) powerLoop .skip) u (1+(3*k+1)) d:=.yes test (by change 0<u.mem 31;exact mode.symm ▸ Nat.zero_lt_one) rest
    exact ⟨2+(1+(3*k+1)),d,by omega,.seq pre go,by simpa [paths] using done,f.trans last⟩

private def bitWord (x:Bool):ℕ:=if x then 1 else 0
private def found (pred:ℕ→Bool) (j:ℕ):=bitWord ((List.range j).any pred)
private theorem updated (pred:ℕ→Bool) (j:ℕ):min 1 (found pred j+bitWord (pred j))=found pred (j+1):=by
  simp only [found,List.range_succ,List.any_append,List.any_cons,List.any_nil,Bool.or_false]
  cases (List.range j).any pred <;>cases pred j <;>decide
private theorem binary (b:Bool):bitWord b≤1:=by cases b <;>decide
private theorem cleared {R q p t m n k total} (s:NatState) (low:128≤q) (cap:q+28<R) (tmp:s.mem 37=q) (size:s.mem 6=total)
    (fit:total<R) (saved:Saved q p t m n k s):
    let pl:Plan:=[(25,0,0),(26,reg 6,total),(27,0,0)]
    let u:=hmem q pl s
    BEval R reset s 3 u ∧ Saved q p t m n k u ∧ Count q 0 total 0 u ∧ Effect q s u:=by
  intro pl u
  obtain ⟨go,frame,_⟩:=hRun pl s low cap tmp (by intro j h;simp [pl] at h;rcases h with rfl|rfl|rfl <;>dsimp only <;>decide) (by
    simp [pl,hOK,Expr.eval,Expr.small,NatState.put,Outside,size,fit];omega)
  refine ⟨go,?_,?_,frame⟩
  · obtain ⟨al,ar,am,an,ak⟩:=saved;constructor <;>simp [u,pl,hmem,NatState.put, *]
  · constructor <;>simp [u,pl,hmem,NatState.put]
private theorem logged {R q p t m n k idx total} (pred:ℕ→Bool) (s:NatState) (low:128≤q) (cap:q+28<R)
    (tmp:s.mem 37=q) (idxFit:idx<R) (ss:Saved q p t m n k s) (co:Count q idx total (found pred idx) s) (bit:s.mem 6=bitWord (pred idx)):
    let pl:Plan:=[(27,emin 1 (get 27+reg 6),found pred (idx+1)),(25,get 25+1,idx+1)]
    let u:=hmem q pl s
    BEval R record s 2 u ∧ Saved q p t m n k u ∧ Count q (idx+1) total (found pred (idx+1)) u ∧ Effect q s u:=by
  intro pl u
  have hi:=binary (pred idx)
  have hj:found pred idx≤1:=binary _
  have check:=valWord s 27 (found pred idx) low cap (by decide) tmp co.found (by omega)
  have first:Value R s (emin 1 (get 27+reg 6)) (found pred (idx+1)):=by
    refine ⟨?_,by change 1<R ∧ (get 27+reg 6).small R s.mem;exact ⟨by omega,check.2,⟨Or.inl (by decide),bit ▸ (by omega)⟩⟩⟩
    change min 1 ((get 27).eval s.mem+s.mem 6)=_;rw [check.1,bit,updated]
  let w:=s.put (q+27) (found pred (idx+1))
  have wordTmp:w.mem 37=q:=by simp [w,NatState.put,Function.update_of_ne (by omega:37≠q+27),tmp]
  have idxRead:w.mem (q+25)=idx:=by simp [w,NatState.put,co.index]
  have other:=valWord w 25 idx low cap (by decide) wordTmp idxRead idxFit
  have second:Value R w (get 25+1) (idx+1):=⟨by change (get 25).eval w.mem+1=idx+1;rw [other.1],other.2,by change 1<R;omega⟩
  obtain ⟨go,frame,_⟩:=hRun pl s low cap tmp (by intro j h;simp [pl] at h;rcases h with rfl|rfl <;>dsimp only <;>decide)
    ⟨first.1,first.2,second.1,second.2,trivial⟩
  refine ⟨go,?_,?_,frame⟩
  · obtain ⟨al,ar,am,an,ak⟩:=ss;constructor <;>simp [pl,u,hmem,NatState.put, *]
  · constructor <;>simp [u,pl,hmem,NatState.put,co.limit]

private theorem batch {R tmp a b p q m n k : ℕ} {xs ys : List ℕ} {edit : Bool}
    (fuel index : ℕ) (s : NatState) (low : 128 ≤ tmp) (cap : tmp+28 < R) (kf : k < R) (fit : paths edit k < R)
    (pa : p+m ≤ xs.length) (tbnd : q+n ≤ ys.length) (indexEq : index+fuel=paths edit k)
    (base : Ready R tmp a b xs ys edit s) (ss : Saved tmp p q m n k s)
    (co : Count tmp index (paths edit k) (found (path edit (reads xs ys) k p q m n) index) s) :
    ∃ (i:ℕ) (d:NatState),i≤(NativeRawApproximatePath.work m k+10)*fuel+1 ∧ BEval R NativeRawApproximateStart.loop s i d ∧
      d.mem (tmp+27)=found (NativeApproximatePath.path edit (reads xs ys) k p q m n) (paths edit k) ∧ Effect tmp s d:=by
  let pred:=NativeApproximatePath.path edit (reads xs ys) k p q m n
  induction fuel generalizing index s with
  | zero=>
    have idx:index=paths edit k:=by omega
    have vi:=valWord s 25 index low cap (by decide) base.temp co.index (by omega)
    have vt:=valWord s 26 (paths edit k) low cap (by decide) base.temp co.limit fit
    have stop:BEval R NativeRawApproximateStart.loop s 1 s:=.stop ⟨vi.2,vt.2⟩ (by rw [vi.1,vt.1];omega)
    exact ⟨1,s,by simp,stop,by rw [←idx];exact co.found,effRefl _⟩
  | succ f ih=>
    have vi:=valWord s 25 index low cap (by decide) base.temp co.index (by omega)
    have vt:=valWord s 26 (paths edit k) low cap (by decide) base.temp co.limit fit
    have ap:=base.firstHigh
    have bp:=base.secondHigh
    let x:=committed (toPlan p q m n k index) s
    obtain ⟨first,job,xf⟩:=restored s low cap base.temp ss co (by omega:p<R) (by omega:q<R) (by omega:m<R) (by omega:n<R) kf (by omega)
    obtain ⟨j,y,bound,run,ok,ip,ot,preserve,_⟩:=native_raw_approximate_match_path.1.1 R tmp a b p q m n k index xs ys edit x
      low (by omega) kf (by omega) pa tbnd (holdAnchor low (promoted xf) base).toAnchor job
    have fy:Frame NativeRawApproximatePath.scratch tmp x y:=⟨ip,ot,preserve⟩
    have reach:=xf.trans fy
    have hy:=holdAnchor low (promoted reach) base
    change y.mem 6=bitWord (pred index) at ok
    obtain ⟨last,saved,marked,raw⟩:=logged pred y low cap hy.temp (by omega:index<R) (savedFrame low reach ss) (countFrame low reach co) ok
    have fAll:=(promoted reach).join raw
    obtain ⟨i,d,cost,rest,found,fr⟩:=ih (index+1) _ (by omega) (holdAnchor low fAll base) saved marked
    have body:=Executes.seq first (Executes.seq run last)
    have go:BEval R NativeRawApproximateStart.loop s (1+(6+(j+2))+i) d:=.more ⟨vi.2,vt.2⟩ (by rw [vi.1,vt.1];omega) body rest
    exact ⟨1+(6+(j+2))+i,d,by rw [Nat.mul_succ];omega,go,found,fAll.join fr⟩

private theorem solutionNat:NativeRawApproximateStart.Natural:=by
  constructor
  · intro R tmp a b p q m n k z xs ys edit s low cap kf fit pa tbnd base job
    have af:=base.firstHigh
    have bf:=base.secondHigh
    let u:=hmem tmp (savePlan p q m n k) s
    obtain ⟨save,fields,uf,credit⟩:=memoize s low cap base.temp job (by omega:p<R) (by omega:q<R) (by omega:m<R) (by omega:n<R) kf
    have ua:=holdAnchor low uf base
    obtain ⟨j,v,powBound,pow,size,vf⟩:=nativePower (q:=tmp) u (by omega:3<R) kf fit credit ua.canEdit
    have sv:=savedFrame low vf fields;have reach:=uf.join (promoted vf)
    have av:=holdAnchor low reach base
    obtain ⟨reset,ss,co,rf⟩:=cleared v low cap av.temp size fit sv
    have before:=reach.join rf
    have anchor:=holdAnchor low before base
    obtain ⟨i,y,cost,body,ans,yf⟩:=batch (paths edit k) 0 _ low cap kf fit pa tbnd (by omega) anchor ss co
    let pred:=NativeApproximatePath.path edit (reads xs ys) k p q m n
    have final:=before.join yf
    have field:=valWord y 27 (found pred (paths edit k)) low cap (by decide) (holdAnchor low final base).temp ans
      (by have h:=binary ((List.range (paths edit k)).any pred);change bitWord _<R;omega)
    let w:=y.put 6 (found pred (paths edit k))
    have endRun:BEval R (.set 6 (get 27)) y 1 w:=by change BEval R _ y 1 (y.put 6 _);rw [←field.1];exact .set field.2
    have ff:Effect tmp s w:=final.join (promoted (regFrame y 6 (found pred (paths edit k)) (by decide)))
    have eq:((List.range (paths edit k)).any pred=true) ↔ 0<(ShortWindow.visit edit (fun p q=>(reads xs ys p q,0)) k p q m n).score:=by
      rw [native_bounded_approximate_match_path.2.2,List.any_eq_true]
      simp only [List.mem_range];rfl
    refine ⟨5+(j+(3+(i+1))),w,by unfold NativeRawApproximateStart.work;omega,.seq save (.seq pow (.seq reset (.seq body endRun))),?_,ff.inp,ff.out,ff.mem,holdAnchor low ff base⟩
    simp only [w,NatState.put,Function.update_self,found,bitWord,eq]
  · have kernel:=native_raw_approximate_match_path.1.2
    dsimp only [NativeRawApproximateStart.program,save,power,powerLoop,reset,NativeRawApproximateStart.loop,NativeRawApproximateStart.step,restore,record,NativeApproximateStart.put,NativeApproximateStart.get,addr,stores,assigns,emin,Cmd.room,Expr.need]
    (repeat' first | exact kernel | apply And.intro) <;>decide

private theorem physicalStart (h:NativeRawApproximateStart.Natural):NativeRawApproximateStart.Physical:=by
  intro σ bits tmp a b p q m n k z xs ys edit s low cap kf fit pa tbnd base job wide P η pc c atPC code start
  obtain ⟨i,w,bound,run,ok,ip,ot,keep,_⟩:=h.1 _ _ _ _ _ _ _ _ _ _ xs ys edit s low cap kf fit pa tbnd base job
  obtain ⟨j,jb,endP,syn,early,charged⟩:=native_command_link NativeRawApproximateStart.program h.2 σ bits wide s w i run P η pc c atPC code start
  exact ⟨j,jb.trans (Nat.mul_le_mul_left _ bound),endP,(syn.mem 6 (by left;decide)).trans ok,
    syn.input.trans (ip.trans start.input.symm),syn.output.trans (ot.trans start.output.symm),
    fun k ext nr rg=>BitVec.eq_of_toNat_eq ((syn.mem k ext).trans ((keep k nr rg).trans (start.mem k ext).symm)),
    fun b hb=>(early b hb).2.2,charged⟩


private theorem boundedScripts : NativeRawApproximateStart.ScriptFit := by
  intro k s σ scale edit seq room
  have large : 2^k ≤ scale := seq.2.1.trans room
  have fit : scale^2 < RangeTree.RAM.cap scale := by
    unfold RangeTree.RAM.cap
    exact (Nat.pow_lt_pow_left (by omega : scale < scale+3) (by decide : 2 ≠ 0)).trans_le
      (Nat.pow_le_pow_right (by omega : 0 < scale+3) (by decide : 2 ≤ 8))
  cases edit
  · change 1 < (scale+3)^8
    exact Nat.one_lt_pow (by decide) (by omega)
  · change 3^k < RangeTree.RAM.cap scale
    have ub : 3^k ≤ (2^k)^2 := by rw [←pow_mul, Nat.mul_comm k 2, pow_mul]; exact Nat.pow_le_pow_left (by decide) _
    exact (ub.trans (Nat.pow_le_pow_left large 2)).trans_lt fit

theorem solution : NativeRawApproximateStart.Natural ∧ NativeRawApproximateStart.Physical ∧ NativeRawApproximateStart.ScriptFit := by
  exact ⟨solutionNat,physicalStart solutionNat,boundedScripts⟩
