-- Prove2me | solution 1 for DynApproxIdx.Main.native_raw_approximate_match_path
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T17:38:26.743457+00:00
-- url     : https://prove2.me/submissions/8f11c253-a845-456c-86c9-43f7b3134672

import Definitions.hex_f0.hex_43.Def_DynApproxIdx_Main_NativeRawApproximatePath
import Theorems.hex_9d.hex_f3.Thm_DynApproxIdx_Main_native_raw_bounded_common_prefix
import Theorems.hex_22.hex_ef.Thm_DynApproxIdx_Main_native_command_link
open DynBrooks DynApproxIdx.Main DynApproxIdx.Main.NativeRawApproximatePath
open DynApproxIdx.Main.NativeApproximatePath (stage handle reads path Job motion choices shift miss)
open DynApproxIdx.Main.NativeLiteralSliceEqual DynApproxIdx.Main.NativeFragmentSplit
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

private theorem keepAnchor {R tmp a b xs ys edit s d} (ql:128≤tmp)
    (f:Frame NativeRawApproximatePath.scratch tmp s d) (anchor:Anchor R tmp a b xs ys edit s) :
    Anchor R tmp a b xs ys edit d := by
  refine ⟨(f.reg ql 16 (by decide) (by decide)).trans anchor.first,
    (f.reg ql 17 (by decide) (by decide)).trans anchor.second,
    (f.reg ql 31 (by decide) (by decide)).trans anchor.canEdit,
    anchor.firstLow,anchor.secondLow,anchor.firstHigh,anchor.secondHigh,anchor.lettersA,anchor.lettersB,?_,?_⟩
  · intro j bound
    exact (f.heap (a+j) smallPath (by have := anchor.firstLow;omega) (by have := anchor.firstHigh;omega)).trans (anchor.wordsA j bound)
  · intro j bound
    exact (f.heap (b+j) smallPath (by have := anchor.secondLow;omega) (by have := anchor.secondHigh;omega)).trans (anchor.wordsB j bound)

private theorem keepJob {tmp p q m n k z s d} (ql:128≤tmp) (f:Frame ({22,25} : Finset ℕ) tmp s d) (a:Job s p q m n k z):Job d p q m n k z:=
  ⟨(f.reg ql 19 (by decide) (by decide)).trans a.left,(f.reg ql 20 (by decide) (by decide)).trans a.right,
   (f.reg ql 62 (by decide) (by decide)).trans a.pattern,(f.reg ql 63 (by decide) (by decide)).trans a.text,
   (f.reg ql 60 (by decide) (by decide)).trans a.credit,(f.reg ql 61 (by decide) (by decide)).trans a.script⟩

private def shape (p q m n k z d i j:ℕ):Plan:=[(19,reg 19+(reg 22+.lit i),p+(d+i)),
  (20,reg 20+(reg 22+.lit j),q+(d+j)),(62,reg 62-(reg 22+.lit i),m-(d+i)),
  (63,reg 63-(reg 22+.lit j),n-(d+j)),(60,reg 60-1,k-1),(61,reg 61/3,z/3)]
private def Timed (R tmp:ℕ) (c:Cmd) (s d:NatState) (cap:ℕ):Prop:=
  ∃n,n≤cap ∧ BEval R c s n d ∧ Frame NativeRawApproximatePath.scratch tmp s d
private theorem weak {R t c s d a b} (ok:Timed R t c s d a) (le:a≤b):Timed R t c s d b:=by
  obtain ⟨i,up,go,f⟩:=ok;exact ⟨i,up.trans le,go,f⟩
private def Value (R:ℕ) (s:NatState) (e:Expr) (x:ℕ):Prop:=e.eval s.mem=x ∧ e.small R s.mem
private theorem vr {R} (s:NatState) (r:ℕ) {x:ℕ} (small:r<64) (eq:s.mem r=x) (ok:x<R):Value R s (reg r) x:=
  ⟨eq,Or.inl small,eq ▸ ok⟩
private theorem vlit {R} (s:NatState) (v:ℕ) (small:v<R):Value R s (.lit v) v:=⟨rfl,small⟩
private theorem yes {R tmp s d e f x y t g n} (a:Value R s e x) (b:Value R s f y) (cond:x<y) (tail:Timed R tmp t s d n):
    Timed R tmp (.ifLt e f t g) s d (1+n):=by
  obtain ⟨n,h,go,frame⟩:=tail
  exact ⟨1+n,by omega,.yes ⟨a.2,b.2⟩ (by rw [a.1,b.1];exact cond) go,frame⟩
private theorem no {R tmp s d e f x y t g n} (a:Value R s e x) (b:Value R s f y) (cond:y≤x) (tail:Timed R tmp g s d n):
    Timed R tmp (.ifLt e f t g) s d (1+n):=by
  obtain ⟨n,h,go,frame⟩:=tail
  exact ⟨1+n,by omega,.no ⟨a.2,b.2⟩ (by rw [a.1,b.1];exact cond) go,frame⟩
private theorem shifted {R tmp p q m n k z d i j} (s:NatState) (job:Job s p q m n k z)
    (read:s.mem 22=d) (big:3<R) (ib:i≤1) (jb:j≤1) (pfit:p<R) (qfit:q<R) (mfit:m<R) (nfit:n<R) (kfit:k<R) (zfit:z<R) (dfit:d<R):
    let u:=committed (shape p q m n k z d i j) s
    Timed R tmp (shift i j) s u 6 ∧ Job u (p+(d+i)) (q+(d+j)) (m-(d+i)) (n-(d+j)) (k-1) (z/3) ∧ u.mem 6=s.mem 6:=by
  intro u
  let pl:=shape p q m n k z d i j
  have act:BEval R (shift i j) s 6 u:=planEval pl s (by
    obtain ⟨hp,hq,hm,hn,hk,hz⟩:=job
    dsimp only [pl,shape,accepted,HAdd.hAdd,Add.add,HSub.hSub,Sub.sub,HDiv.hDiv,Div.div]
    simp [Expr.eval,Expr.small,Op.nat,NatState.put,Outside,hp,hq,hm,hn,hk,hz,read,pfit,qfit,mfit,nfit,kfit,zfit,dfit,big]
    all_goals omega)
  refine ⟨⟨6,le_rfl,act,planChanges pl s ?_⟩,?_,?_⟩
  · intro l h;simp [pl,shape] at h;rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;>dsimp only <;>decide
  · constructor <;>simp [u,shape,committed,NatState.put]
  · simp [u,shape,committed,NatState.put]

private inductive Act where | halt (ok:Bool) | move (i j:ℕ)
private def act (edit:Bool) (z k m n d:ℕ):Act:=
  if d=m then .halt true else match k with
  | 0=>.halt false
  | _+1=>match motion edit z d n with | none=>.halt false | some (i,j)=>.move i j
private def land (p q m n k z d:ℕ) (s:NatState):Act→NatState
  | .halt b=>s.put 6 (if b then 1 else 0)
  | .move i j=>committed (shape p q m n k z d i j) s
private theorem controls {R tmp p q m n k z d edit} (s:NatState) (job:Job s p q m n k z) (read:s.mem 22=d)
    (flag:s.mem 31=(if edit then 1 else 0)) (big:3<R) (pfit:p<R) (qfit:q<R) (mfit:m<R) (nfit:n<R) (kfit:k<R) (zfit:z<R)
    (dm:d ≤ m) (dn:d≤n):
    Timed R tmp handle s (land p q m n k z d s (act edit z k m n d)) 12:=by
  have dr:=vr s 22 (by decide) read (dm.trans_lt mfit)
  have mr:=vr s 62 (by decide) job.pattern mfit
  have nr:=vr s 63 (by decide) job.text nfit
  have kr:=vr s 60 (by decide) job.credit kfit
  have flagFit:(if edit then 1 else 0)<R:=by split <;>omega
  have mode:=vr s 31 (by decide) flag flagFit
  have zero:=vlit s 0 (by omega:0<R)
  have one:=vlit s 1 (by omega:1<R)
  have two:=vlit s 2 (by omega:2<R)
  have tag:Value R s (reg 61%3) (z%3):=⟨by change s.mem 61%3=z%3;rw [job.script],(vr s 61 (by decide) job.script zfit).2,by change 3<R;omega⟩
  have stop (b:Bool):Timed R tmp (.set 6 (.lit (if b then 1 else 0))) s (s.put 6 (if b then 1 else 0)) 1:=
    ⟨1,le_rfl,.set (by change (if b then 1 else 0)<R;split <;>omega),regFrame s 6 _ (by decide)⟩
  have move (i j:ℕ) (hi:i≤1) (hj:j≤1):Timed R tmp (shift i j) s (land p q m n k z d s (.move i j)) 6:=
    (shifted s job read big hi hj pfit qfit mfit nfit kfit zfit (dm.trans_lt mfit)).1
  by_cases done:d=m
  · rw [act.eq_def,if_pos done];exact weak (no dr mr (by omega) (stop true)) (by decide)
  · have active:d < m:=by omega
    rw [act.eq_def,if_neg done]
    cases k with
    | zero=>exact weak (yes dr mr active (no zero kr le_rfl (stop false))) (by decide)
    | succ k=>
      apply weak (yes dr mr active (yes zero kr (Nat.zero_lt_succ _) ?_)) (show 1+(1+10)≤12 by decide)
      by_cases endT:d=n
      · cases edit
        · simp only [motion,if_pos endT,Bool.false_eq_true,if_false]
          exact weak (no dr nr (by omega) (no zero mode le_rfl (stop false))) (by decide)
        · simp only [motion,if_pos endT,if_true]
          exact weak (no dr nr (by omega) (yes zero mode Nat.zero_lt_one (move 1 0 (by decide) (by decide)))) (by decide)
      · have openT:d<n:=by omega
        cases edit
        · simp only [motion,if_neg endT,Bool.false_eq_true,if_false]
          exact weak (yes dr nr openT (no zero mode le_rfl (move 1 1 (by decide) (by decide)))) (by decide)
        · simp only [motion,if_neg endT,if_true]
          by_cases first:z%3<1
          · rw [if_pos first]
            exact weak (yes dr nr openT (yes zero mode Nat.zero_lt_one (yes tag one first (move 1 0 (by decide) (by decide))))) (by decide)
          · rw [if_neg first];by_cases second:z%3<2
            · rw [if_pos second]
              exact weak (yes dr nr openT (yes zero mode Nat.zero_lt_one (no tag one (by omega) (yes tag two second (move 0 1 (by decide) (by decide)))))) (by decide)
            · rw [if_neg second]
              exact weak (yes dr nr openT (yes zero mode Nat.zero_lt_one (no tag one (by omega) (no tag two (by omega) (move 1 1 (by decide) (by decide)))))) (by decide)

private theorem windowRead {R tmp a b p q m n k z : ℕ} {xs ys : List ℕ} {edit : Bool}
    (s : NatState) (low : 128 ≤ tmp) (cap : tmp < R) (pa : p+m ≤ xs.length) (tbnd : q+n ≤ ys.length)
    (base : Anchor R tmp a b xs ys edit s) (job : Job s p q m n k z) :
    let d:=min (min m n) (reads xs ys p q)
    ∃ (i : ℕ) (u v : NatState), i ≤ 4*m+7 ∧ BEval R stage s 1 u ∧
      BEval R NativeRawPrefix.program u i v ∧ v.mem 22=d ∧ Job v p q m n k z ∧ v.mem 6=s.mem 6 ∧
      Frame NativeRawApproximatePath.scratch tmp s v := by
  intro d
  have alen:=base.firstHigh
  have blen:=base.secondHigh
  let u:=s.put 21 (min m n)
  have st:BEval R stage s 1 u:=by
    have test:(emin (reg 62) (reg 63)).eval s.mem=min m n:=by change min (s.mem 62) (s.mem 63)=min m n;rw [job.pattern,job.text]
    have sm:(emin (reg 62) (reg 63)).small R s.mem:=⟨⟨Or.inl (by decide),job.pattern ▸ (by omega:m<R)⟩,⟨Or.inl (by decide),job.text ▸ (by omega:n<R)⟩⟩
    change BEval R _ s 1 (s.put 21 (min m n));rw [←test];exact .set sm
  have uf:Frame NativeRawApproximatePath.scratch tmp s u:=regFrame s 21 _ (by decide)
  have base':=keepAnchor low uf base
  have job':Job u p q m n k z:=by obtain ⟨h1,h2,h3,h4,h5,h6⟩:=job;constructor <;>simp [u,NatState.put, *]
  have ins:NativeRawPrefix.Input R a b p q (min m n) xs ys u:=
    ⟨base'.firstLow,base'.secondLow,by omega,by omega,(Nat.add_le_add_left (Nat.min_le_left ..) _).trans pa,
      (Nat.add_le_add_left (Nat.min_le_right ..) _).trans tbnd,base'.lettersA,base'.lettersB,
      base'.wordsA,base'.wordsB,base'.first,base'.second,job'.left,job'.right⟩
  obtain ⟨i,v,bound,query,ans,ip,ot,preserve⟩:=native_raw_bounded_common_prefix.1 R a b p q (min m n) xs ys u ins (by simp [u,NatState.put])
  have vf:Frame ({22,25}:Finset ℕ) tmp u v:=⟨ip,ot,fun j no _=>preserve j (by aesop) (by aesop)⟩
  exact ⟨i,u,v,bound.trans (by have := Nat.min_le_left m n;omega),st,query,ans,keepJob low vf job',
    (vf.reg low 6 (by decide) (by decide)).trans (by simp [u,NatState.put]),
    uf.trans (vf.widen (by decide))⟩

private theorem nextChoice (edit:Bool) (z k m n d i j:ℕ) (dm:d ≤ m) (dn:d≤n) (choose:act edit z k m n d=.move i j):
    0<k ∧ i≤1 ∧ j≤1 ∧ d+i ≤ m ∧ d+j≤n:=by
  by_cases done:d=m
  · simp [act,done] at choose
  cases k with
  | zero=>simp [act,done] at choose
  | succ k=>
    simp only [act,if_neg done,motion] at choose
    cases edit <;>by_cases last:d=n <;>by_cases low:z%3<1 <;>by_cases mid:z%3<2 <;>
      simp only [last,low,mid,ite_true,ite_false,Bool.false_eq_true] at choose <;> simp at choose <;>omega

private theorem answer (edit:Bool) (read:ℕ→ℕ→ℕ) (p q m n k z:ℕ):
    let d:=min (min m n) (read p q)
    NativeApproximatePath.path edit read k p q m n z=
      match act edit z k m n d with
      | .halt b=>b
      | .move i j=>NativeApproximatePath.path edit read (k-1) (p+(d+i)) (q+(d+j)) (m-(d+i)) (n-(d+j)) (z/3):=by
  intro d
  conv_lhs=>rw [NativeApproximatePath.path.eq_def]
  have hd:min (min m n) (read p q)=d:=rfl
  by_cases done:d=m
  · simp only [hd,if_pos done,act]
  · cases k with
    | zero=>simp only [hd,if_neg done,act]
    | succ k=>simp only [hd,if_neg done,act];cases h:motion edit z d n with
      | none=>rfl
      | some v=>cases v;rfl

private theorem drive {R tmp a b : ℕ} {xs ys : List ℕ} {edit : Bool}
    (k p q m n z : ℕ) (s : NatState) (low : 128 ≤ tmp) (cap : tmp < R) (kf : k < R) (zf : z < R)
    (pa : p+m ≤ xs.length) (tbnd : q+n ≤ ys.length)
    (base : Anchor R tmp a b xs ys edit s) (job : Job s p q m n k z) (running : s.mem 6=2):
    ∃ (ticks : ℕ) (d : NatState), ticks ≤ (4*m+21)*(k+1)+1 ∧ BEval R NativeRawApproximatePath.loop s ticks d ∧
      d.mem 6=(if path edit (reads xs ys) k p q m n z then 1 else 0) ∧ Frame NativeRawApproximatePath.scratch tmp s d := by
  induction k using Nat.strong_induction_on generalizing s p q m n z with
  | h k ih=>
    let dist:=min (min m n) (reads xs ys p q)
    have dm:dist ≤ m:=(Nat.min_le_left ..).trans (Nat.min_le_left ..)
    have dn:dist≤n:=(Nat.min_le_left ..).trans (Nat.min_le_right ..)
    obtain ⟨i,u,v,lookupBound,st,query,reply,jv,bit,vf⟩:=windowRead s low cap pa tbnd base job
    change v.mem 22=dist at reply
    have live:v.mem 6=2:=bit.trans running
    have alen:=base.firstHigh
    have blen:=base.secondHigh
    let choice:=act edit z k m n dist
    let x:=land p q m n k z dist v choice
    have more:=keepAnchor low vf base
    obtain ⟨j,jb,branch,xf⟩:=controls (tmp:=tmp) v jv reply more.canEdit (by omega:3<R) (by omega:p<R) (by omega:q<R)
      (by omega:m<R) (by omega:n<R) kf zf dm dn
    have tick:BEval R NativeRawApproximatePath.step s (1+(i+j)) x:=.seq st (.seq query branch)
    have frame:Frame NativeRawApproximatePath.scratch tmp s x:=vf.trans xf
    have gate:(1:Expr).small R s.mem ∧ (reg 6).small R s.mem:=⟨by change 1<R;omega,⟨Or.inl (by decide),running ▸ (by omega:2<R)⟩⟩
    have active:(1:Expr).eval s.mem<(reg 6).eval s.mem:=by change 1<s.mem 6;omega
    have eq:=answer edit (reads xs ys) p q m n k z
    change NativeApproximatePath.path edit (reads xs ys) k p q m n z=(match choice with | .halt c=>c | .move i j=>NativeApproximatePath.path edit (reads xs ys) (k-1) (p+(dist+i)) (q+(dist+j)) (m-(dist+i)) (n-(dist+j)) (z/3)) at eq
    cases motionEq:choice with
    | halt ok=>
      have hit:x.mem 6=(if ok then 1 else 0):=by simp [x,motionEq,land,NatState.put]
      have xbit:x.mem 6≤1:=by rw [hit];split <;>omega
      have stop:BEval R NativeRawApproximatePath.loop x 1 x:=.stop ⟨by change 1<R;omega,⟨Or.inl (by decide),by omega⟩⟩ (by exact xbit)
      have bound:1≤k+1:=by omega
      have wide:=Nat.mul_le_mul_left (4*m+21) bound
      rw [Nat.mul_one] at wide;rw [motionEq] at eq
      exact ⟨1+(1+(i+j))+1,x,by omega,.more gate active tick stop,by rw [eq];exact hit,frame⟩
    | move a' b'=>
      obtain ⟨credit,ai,bi,pa',tb'⟩:=nextChoice edit z k m n dist a' b' dm dn motionEq
      obtain ⟨_,jobs,xb⟩:=shifted (tmp:=tmp) v jv reply (by omega:3<R) ai bi (by omega:p<R) (by omega:q<R)
        (by omega:m<R) (by omega:n<R) kf zf (by omega:dist<R)
      have eqx:x=committed (shape p q m n k z dist a' b') v:=by simp [x,motionEq,land]
      rw [←eqx] at jobs xb
      obtain ⟨h,w,bd,back,ok,ff⟩:=ih (k-1) (by omega) _ _ _ _ _ x (by omega) (by omega) (by omega) (by omega) (keepAnchor low frame base) jobs (xb.trans live)
      have smaller:=(by have := Nat.sub_le m (dist+a'); omega : 4*(m-(dist+a'))+21 ≤ 4*m+21)
      have mult:=Nat.mul_le_mul_right (k-1+1) smaller
      have charge:4*m+21+(4*m+21)*(k-1+1)=(4*m+21)*(k+1):=by
        rw [show k-1+1=k by omega,Nat.mul_succ];omega
      rw [motionEq] at eq
      exact ⟨1+(1+(i+j))+h,w,by omega,.more gate active tick back,by rw [eq];exact ok,frame.trans ff⟩

private theorem natPath : NativeRawApproximatePath.Natural := by
  constructor
  · intro R tmp a b p q m n k z xs ys edit s low cap kf zf pa tbnd base job
    let u:=s.put 6 2
    have start:BEval R (.set 6 2) s 1 u:=.set (by change 2<R;omega)
    have uf:Frame NativeRawApproximatePath.scratch tmp s u:=regFrame s 6 2 (by decide)
    have j:Job u p q m n k z:=by obtain ⟨h1,h2,h3,h4,h5,h6⟩:=job;constructor <;>simp [u,NatState.put, *]
    obtain ⟨i,w,bound,done,flag,frame⟩:=drive k p q m n z u low cap kf zf pa tbnd (keepAnchor low uf base) j (by simp [u,NatState.put])
    have final:=uf.trans frame
    exact ⟨1+i,w,by unfold NativeRawApproximatePath.work;omega,.seq start done,flag,final.inp,final.out,final.mem,keepAnchor low final base⟩
  · have lce:=native_raw_bounded_common_prefix.2
    dsimp only [NativeRawApproximatePath.program,NativeRawApproximatePath.loop,NativeRawApproximatePath.step,NativeApproximatePath.stage,NativeApproximatePath.handle,choices,shift,miss,assigns,emin,Cmd.room,Expr.need]
    (repeat' first | exact lce | apply And.intro) <;>decide

private theorem nativePath (h : NativeRawApproximatePath.Natural) : NativeRawApproximatePath.Physical := by
  intro σ bits tmp a b p q m n k z xs ys edit s ql cap kf zf pa tbnd anchor job wide P η pc c atPC code start
  obtain ⟨i,w,bound,run,ok,ip,ot,keep,_⟩:=h.1 _ _ _ _ _ _ _ _ _ _ xs ys edit s ql cap kf zf pa tbnd anchor job
  obtain ⟨j,jb,endP,syn,early,charged⟩:=native_command_link NativeRawApproximatePath.program h.2 σ bits wide s w i run P η pc c atPC code start
  exact ⟨j,jb.trans (Nat.mul_le_mul_left _ bound),endP,(syn.mem 6 (by left;decide)).trans ok,
    syn.input.trans (ip.trans start.input.symm),syn.output.trans (ot.trans start.output.symm),
    fun k ext nr rg=>BitVec.eq_of_toNat_eq ((syn.mem k ext).trans ((keep k nr rg).trans (start.mem k ext).symm)),
    fun b hb=>(early b hb).2.2,charged⟩

theorem solution : NativeRawApproximatePath.Natural ∧ NativeRawApproximatePath.Physical := by
  exact ⟨natPath,nativePath natPath⟩
