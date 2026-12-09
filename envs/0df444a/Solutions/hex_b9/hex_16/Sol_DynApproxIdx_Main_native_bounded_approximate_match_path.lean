-- Prove2me | solution 1 for DynApproxIdx.Main.native_bounded_approximate_match_path
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T21:54:49.534466+00:00
-- url     : https://prove2.me/submissions/87d7d1a0-ad82-4add-a77f-251d339d33c4

import Definitions.hex_1d.hex_32.Def_DynApproxIdx_Main_NativeApproximatePath
import Theorems.hex_dc.hex_6c.Thm_DynApproxIdx_Main_native_persistent_bounded_lce
import Theorems.hex_22.hex_ef.Thm_DynApproxIdx_Main_native_command_link
open DynBrooks DynApproxIdx.Main DynApproxIdx.Main.NativeApproximatePath
open DynApproxIdx.Main.NativePersistentLCE DynApproxIdx.Main.NativeLiteralSliceEqual DynApproxIdx.Main.NativeFragmentSplit
open DynApproxIdx.Main.NativeFragmentEndpoint DynApproxIdx.Main.NativeContextRead DynApproxIdx.Main.NativeParseInfo
open DynApproxIdx.Main.NativeNumericFormation DynApproxIdx.Main.SignatureArena DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.RangeTree.RAM.Expr (reg)
open DynApproxIdx.Main.ErrataDivergence (lcp)
open DynApproxIdx.Main.FixedScaleController (PassRow rowAt rowAddress)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

private theorem allCodes (k:ℕ) (f g h:ℕ→Prop):
    (∃z,z<3^(k+1) ∧ (if z%3<1 then f (z/3) else if z%3<2 then g (z/3) else h (z/3))) ↔
      (∃z,z<3^k ∧ f z) ∨ (∃z,z<3^k ∧ g z) ∨ (∃z,z<3^k ∧ h z):=by
  rw [pow_succ];constructor
  · rintro ⟨z,cap,ok⟩;split at ok
    · exact Or.inl ⟨z/3,by omega,ok⟩
    · split at ok
      · exact Or.inr (Or.inl ⟨z/3,by omega,ok⟩)
      · exact Or.inr (Or.inr ⟨z/3,by omega,ok⟩)
  · rintro (⟨z,cap,ok⟩|⟨z,cap,ok⟩|⟨z,cap,ok⟩)
    · refine ⟨3*z,by omega,?_⟩;rw [if_pos (by omega),show 3*z/3=z by omega];exact ok
    · refine ⟨3*z+1,by omega,?_⟩;rw [if_neg (by omega),if_pos (by omega),show (3*z+1)/3=z by omega];exact ok
    · refine ⟨3*z+2,by omega,?_⟩;rw [if_neg (by omega),if_neg (by omega),show (3*z+2)/3=z by omega];exact ok

private theorem forcedCodes (k:ℕ) (f:ℕ→Prop):
    (∃z,z<3^(k+1) ∧ f (z/3)) ↔ ∃z,z<3^k ∧ f z:=by
  rw [pow_succ];constructor
  · rintro ⟨z,cap,ok⟩;exact ⟨z/3,by omega,ok⟩
  · rintro ⟨z,cap,ok⟩;exact ⟨3*z,by omega,by simpa using ok⟩

private theorem enumerate : NativeApproximatePath.Enumeration:=by
  intro edit rd k
  let value:=fun p q=>(rd p q).1
  induction k with
  | zero=>
    intro p q m n
    unfold ShortWindow.visit NativeApproximatePath.path
    by_cases h:min (min m n) (rd p q).1=m
    · simp only [h,ShortWindow.charge,ShortWindow.stop,ite_true,and_true]
      exact ⟨fun _=>⟨0,by cases edit <;>simp [paths]⟩,fun _=>by decide⟩
    · simp only [if_neg h,ShortWindow.charge,ShortWindow.stop,Bool.false_eq_true,if_false,Nat.lt_irrefl,and_false,exists_false]
  | succ k ih=>
    intro p q m n
    let d:=min (min m n) (rd p q).1
    have hd:min (min m n) (rd p q).1=d:=rfl
    have count:0<paths edit (k+1):=by cases edit <;>simp [paths]
    by_cases finish:d=m
    · change 0<(ShortWindow.visit edit rd (k+1) p q m n).score ↔ _
      unfold ShortWindow.visit NativeApproximatePath.path
      change 0<(ShortWindow.charge (if d=m then _ else _) _).score ↔ ∃z,z<paths edit (k+1) ∧ (if d=m then true else _)=true
      simp only [hd,if_pos finish,ShortWindow.charge,ShortWindow.stop,ite_true,and_true]
      exact ⟨fun _=>⟨0,count⟩,fun _=>Nat.zero_lt_one⟩
    · let del z:=NativeApproximatePath.path edit value k (p+d+1) (q+d) (m-(d+1)) (n-d) z=true
      let ins z:=NativeApproximatePath.path edit value k (p+d) (q+d+1) (m-d) (n-(d+1)) z=true
      let sub z:=NativeApproximatePath.path edit value k (p+d+1) (q+d+1) (m-(d+1)) (n-(d+1)) z=true
      have delI:=ih (p+d+1) (q+d) (m-(d+1)) (n-d)
      have insI:=ih (p+d) (q+d+1) (m-d) (n-(d+1))
      have subI:=ih (p+d+1) (q+d+1) (m-(d+1)) (n-(d+1))
      unfold ShortWindow.visit NativeApproximatePath.path
      change 0<(ShortWindow.charge (if d=m then _ else _) _).score ↔ ∃z,z<paths edit (k+1) ∧ (if d=m then true else _)=true
      simp only [hd,if_neg finish]
      by_cases endText:d=n
      · cases edit
        · simp [endText,motion,ShortWindow.charge,ShortWindow.stop]
        · have e:=forcedCodes k del
          rw [endText] at delI
          simpa [endText,motion,ShortWindow.charge,paths,del,value,Nat.add_assoc] using delI.trans (by simpa [del,value,endText,paths,Nat.add_assoc] using e.symm)
      · cases edit
        · simpa [endText,motion,ShortWindow.charge,paths,value,Nat.add_assoc] using subI
        · have choices:=allCodes k del ins sub
          have joined:=or_congr delI (or_congr insI subI)
          have grammar:(∀z,((match motion true z d n with
            | none=>false
            | some (i,j)=>NativeApproximatePath.path true value k (p+(d+i)) (q+(d+j)) (m-(d+i)) (n-(d+j)) (z/3))=true) ↔
            (if z%3<1 then del (z/3) else if z%3<2 then ins (z/3) else sub (z/3))):=by
            intro z;by_cases a:z%3<1 <;>by_cases b:z%3<2 <;>simp [motion,endText,a,b,del,ins,sub,Nat.add_assoc]
          have branches:=choices.symm.trans (exists_congr (fun z=>and_congr_right (fun _=>(grammar z).symm)))
          have total:=joined.trans branches
          simp only [if_neg endText,if_true,ShortWindow.charge,ShortWindow.combine,Nat.add_pos_iff_pos_or_pos]
          constructor
          · intro pos;obtain ⟨z,bound,ok⟩:=total.mp pos
            refine ⟨z,bound,?_⟩
            cases h:motion true z d n with
            | none=>simp only [h,Bool.false_eq_true] at ok
            | some ij=>obtain ⟨i,j⟩:=ij;simpa only [h] using ok
          · rintro ⟨z,bound,ok⟩;apply total.mpr;refine ⟨z,bound,?_⟩
            cases h:motion true z d n with
            | none=>simp only [h,Bool.false_eq_true] at ok
            | some ij=>obtain ⟨i,j⟩:=ij;simpa only [h] using ok
private abbrev W:=List ParseSymbol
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

private theorem smallLCE (i:ℕ) (h:i∈NativePersistentLCE.scratch):i<64:=by
  simp [NativePersistentLCE.scratch,NativeLiteralSliceEqual.scratch,rowCells,NativeFragmentSplit.scratch,NativeFragmentEndpoint.scratch,NativeContextRead.scratch] at h;omega
private theorem lceFrame {q s d} (f:Frame NativeLiteralSliceEqual.scratch q s d):Frame NativePersistentLCE.scratch q s d:=f.widen (Finset.subset_union_left ..)
private theorem planChanges {I q} (a:Plan) (s:NatState) (keys:∀k∈a,k.1∈I) : Frame I q s (committed a s):=by
  obtain ⟨ip,ot,keep⟩:=planFrame a s
  exact ⟨ip,ot,fun j nj _=>keep j (fun k inc eq=>nj (eq ▸ keys k inc))⟩
private theorem storedFrame {m m' : ℕ→ℕ} {p a} (h : stored m p a)
    (f : ∀i,p+10 ≤ i → i<p+19 → m' i=m i) : stored m' p a := by
  intro i hi;have small : i<9 := by simpa [Summary.words] using hi
  exact (f _ (by omega) (by omega)).trans (h i hi)

private theorem treeFrame {R C q p} {measure : Bin→Summary} {s d : NatState} (t : Bin) (whereAt : treeAt R C q measure s.mem p t) (f : ∀j,128≤j → j<q → d.mem j=s.mem j) :
    treeAt R C q measure d.mem p t := by
  induction t generalizing p with
  | tip k id =>
    obtain ⟨pl,ph,cl,ch,record,eqc,small,_⟩:=whereAt
    exact ⟨pl,ph,cl,ch,storedFrame record (fun j lo hi=>f _ (by omega) (by omega)),eqc,small,trivial⟩
  | fork deg a b ia ib =>
    obtain ⟨pl,ph,cl,ch,record,eqc,small,h1,h2⟩:=whereAt
    refine ⟨pl,ph,cl,ch,storedFrame record (fun j lo hi=>f _ (by omega) (by omega)),eqc,small,?_,?_⟩
    · rw [f (p+5) (by omega) (by omega)];exact ia h1
    · rw [f (p+6) (by omega) (by omega)];exact ib h2


private theorem transRow {R q adr name inv op xs a} {s d:NatState} (ok:RowSource R q adr name inv op xs a s.mem)
    (keep:∀j,128≤j → j<q → d.mem j=s.mem j):RowSource R q adr name inv op xs a d.mem:=by
  refine {ok with entry:=?_,tree:=?_}
  · intro j;have lo:=ok.low;have hi:=ok.endRow;have small:=j.2
    exact (keep _ (by simp [rowAddress];omega) (by simp [rowAddress];omega)).trans (ok.entry j)
  · obtain ⟨row,t,decode⟩:=a;cases t with
    | none=>trivial
    | some t=>exact ⟨treeFrame _ ok.tree.1 keep,ok.tree.2⟩
private theorem transDirectory {R q ta tb name inv} {s d:NatState} (da db:ℕ) (xs ys:W) (rs:List Round)
    (ok:Directory R q ta tb name inv s.mem da db xs ys rs) (keep:∀j,128≤j → j<q → d.mem j=s.mem j):
    Directory R q ta tb name inv d.mem da db xs ys rs:=by
  induction rs generalizing da db xs ys with
  | nil=>
    obtain ⟨a,b⟩:=ok
    exact ⟨{a with stored:=(keep ta a.low a.high).trans a.stored},{b with stored:=(keep tb b.low b.high).trans b.stored}⟩
  | cons h t ih=>exact ⟨transRow ok.1 keep,transRow ok.2.1 keep,ih _ _ _ _ ok.2.2⟩
private theorem rowFit {R q d name inv op xs a m} (ok:RowSource R q d name inv op xs a m) (zero:0<R):xs.length<R:=by
  rw [←ok.content]
  obtain ⟨row,t,decode⟩:=a;cases t with
  | none=>exact zero
  | some t=>exact ok.tree.2.count

@[local simp] private theorem eadd (a b:Expr) (m:ℕ→ℕ):(a+b).eval m=a.eval m+b.eval m:=rfl
@[local simp] private theorem esub (a b:Expr) (m:ℕ→ℕ):(a-b).eval m=a.eval m-b.eval m:=rfl
@[local simp] private theorem emul (a b:Expr) (m:ℕ→ℕ):(a*b).eval m=a.eval m*b.eval m:=rfl
@[local simp] private theorem sadd (a b:Expr) (R:ℕ) (m:ℕ→ℕ):(a+b).small R m ↔ a.small R m ∧ b.small R m:=Iff.rfl
@[local simp] private theorem ssub (a b:Expr) (R:ℕ) (m:ℕ→ℕ):(a-b).small R m ↔ a.small R m ∧ b.small R m:=Iff.rfl
@[local simp] private theorem smul (a b:Expr) (R:ℕ) (m:ℕ→ℕ):(a*b).small R m ↔ a.small R m ∧ b.small R m:=Iff.rfl
@[local simp] private theorem ediv (a b:Expr) (m:ℕ→ℕ):(a/b).eval m=a.eval m/b.eval m:=rfl
@[local simp] private theorem sdiv (a b:Expr) (R:ℕ) (m:ℕ→ℕ):(a/b).small R m ↔ a.small R m ∧ b.small R m:=Iff.rfl
private theorem populations {R q ta tb da db name inv m xs ys} (rs:List Round)
    (dir:Directory R q ta tb name inv m da db xs ys rs) (pos:1<R) : xs.length<R ∧ ys.length<R:=by
  cases rs with
  | nil=>obtain ⟨a,b⟩:=dir;exact ⟨a.single.trans_lt pos,b.single.trans_lt pos⟩
  | cons h t=>exact ⟨rowFit dir.1 (by omega),rowFit dir.2.1 (by omega)⟩
private theorem smallPath (i:ℕ) (h:i∈NativeApproximatePath.scratch):i<64:=by
  simp [NativeApproximatePath.scratch,NativePersistentLCE.scratch,NativeLiteralSliceEqual.scratch,rowCells,NativeFragmentSplit.scratch,NativeFragmentEndpoint.scratch,NativeContextRead.scratch] at h;omega
private theorem pathFrame {q s d} (f:Frame NativePersistentLCE.scratch q s d):Frame NativeApproximatePath.scratch q s d:=f.widen (Finset.subset_union_left ..)
private theorem regFrame {I q} (s:NatState) (r v:ℕ) (mem:r∈I):Frame I q s (s.put r v):=by
  refine ⟨rfl,rfl,?_⟩;intro j no _
  have ne:j≠r:=fun eq=>no (eq ▸ mem)
  simp [NatState.put,Function.update_of_ne ne]
private theorem keepAnchor {tmp da db ta tb depth edit s d} (ql:128≤tmp) (f:Frame NativeApproximatePath.scratch tmp s d)
    (a:Anchor s da db tmp ta tb depth edit):Anchor d da db tmp ta tb depth edit:=
  ⟨(f.reg ql 16 (by decide) (by decide)).trans a.first,(f.reg ql 17 (by decide) (by decide)).trans a.second,
   (f.reg ql 18 (by decide) (by decide)).trans a.depth,(f.reg ql 37 (by decide) (by decide)).trans a.temp,
   (f.reg ql 42 (by decide) (by decide)).trans a.topA,(f.reg ql 59 (by decide) (by decide)).trans a.topB,
   (f.reg ql 31 (by decide) (by decide)).trans a.canEdit⟩
private theorem keepJob {tmp p q m n k z s d} (ql:128≤tmp) (f:Frame NativePersistentLCE.scratch tmp s d) (a:Job s p q m n k z):Job d p q m n k z:=
  ⟨(f.reg ql 19 (by decide) (by decide)).trans a.left,(f.reg ql 20 (by decide) (by decide)).trans a.right,
   (f.reg ql 62 (by decide) (by decide)).trans a.pattern,(f.reg ql 63 (by decide) (by decide)).trans a.text,
   (f.reg ql 60 (by decide) (by decide)).trans a.credit,(f.reg ql 61 (by decide) (by decide)).trans a.script⟩

private def shape (p q m n k z d i j:ℕ):Plan:=[(19,reg 19+(reg 22+.lit i),p+(d+i)),
  (20,reg 20+(reg 22+.lit j),q+(d+j)),(62,reg 62-(reg 22+.lit i),m-(d+i)),
  (63,reg 63-(reg 22+.lit j),n-(d+j)),(60,reg 60-1,k-1),(61,reg 61/3,z/3)]
private def Timed (R tmp:ℕ) (c:Cmd) (s d:NatState) (cap:ℕ):Prop:=
  ∃n,n≤cap ∧ BEval R c s n d ∧ Frame NativeApproximatePath.scratch tmp s d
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
    simp [pl,shape,accepted,Expr.eval,Expr.small,Op.nat,NatState.put,Outside,hp,hq,hm,hn,hk,hz,read,pfit,qfit,mfit,nfit,kfit,zfit,dfit,big]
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

private theorem monotoneRead (rs:List Round) {m n:ℕ} (h:m≤n):NativePersistentLCE.work m rs≤NativePersistentLCE.work n rs:=by
  unfold NativePersistentLCE.work
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.clog_mono_right 2 (by omega))) _
private theorem windowRead {R tmp da db ta tb p q m n k z:ℕ} {a b:List ℕ} {rs:List Round} {name:ParseSymbol→ℕ} {inv:ℕ→ParseSymbol} {edit:Bool}
    (s:NatState) (low:128≤tmp) (cap:tmp+19<R) (df:da<R) (ef:db<R) (cf:rs.length<R)
    (pa:p+m≤a.length) (tbnd:q+n≤b.length)
    (data:Directory R tmp ta tb name inv s.mem da db (a.map ParseSymbol.letter) (b.map ParseSymbol.letter) rs)
    (base:Anchor s da db tmp ta tb rs.length edit) (job:Job s p q m n k z):
    let d:=min (min m n) (reads a b p q)
    ∃ (i:ℕ) (u v:NatState),i≤NativePersistentLCE.work m rs ∧ BEval R NativeApproximatePath.stage s 1 u ∧
      BEval R NativePersistentLCE.program u i v ∧ v.mem 22=d ∧ Job v p q m n k z ∧ v.mem 6=s.mem 6 ∧ Frame NativeApproximatePath.scratch tmp s v:=by
  intro d
  obtain ⟨lenA,lenB⟩:=populations rs data (by omega:1<R)
  simp only [List.length_map] at lenA lenB
  let u:=s.put 21 (min m n)
  have st:BEval R NativeApproximatePath.stage s 1 u:=by
    have test:(emin (reg 62) (reg 63)).eval s.mem=min m n:=by change min (s.mem 62) (s.mem 63)=min m n;rw [job.pattern,job.text]
    have sm:(emin (reg 62) (reg 63)).small R s.mem:=⟨⟨Or.inl (by decide),job.pattern ▸ (by omega:m<R)⟩,⟨Or.inl (by decide),job.text ▸ (by omega:n<R)⟩⟩
    change BEval R _ s 1 (s.put 21 (min m n));rw [←test];exact .set sm
  have uf:Frame NativeApproximatePath.scratch tmp s u:=regFrame s 21 _ (by decide)
  have data':=transDirectory (d:=u) _ _ _ _ _ data (fun j=>uf.heap j smallPath)
  have base':=keepAnchor low uf base
  have job':Job u p q m n k z:=by obtain ⟨h1,h2,h3,h4,h5,h6⟩:=job;constructor <;>simp [u,NatState.put, *]
  have ins:Inputs u da db tmp ta tb rs.length p q (min m n):=
    ⟨base'.first,base'.second,base'.depth,base'.temp,base'.topA,base'.topB,job'.left,job'.right,by simp [u,NatState.put]⟩
  obtain ⟨i,v,bound,query,ans,ip,ot,preserve⟩:=native_persistent_bounded_lce.1.1 R tmp da db ta tb p q (min m n) name inv a b rs u
    low cap df ef cf (by omega) (by omega) (by omega) data' ins
  have vf:Frame NativePersistentLCE.scratch tmp u v:=⟨ip,ot,preserve⟩
  exact ⟨i,u,v,bound.trans (monotoneRead rs (Nat.min_le_left ..)),st,query,ans,keepJob low vf job',
    (vf.reg low 6 (by decide) (by decide)).trans (by simp [u,NatState.put]),uf.trans (pathFrame vf)⟩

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

private theorem drive {R tmp da db ta tb:ℕ} {a b:List ℕ} {rs:List Round} {name:ParseSymbol→ℕ} {inv:ℕ→ParseSymbol} {edit:Bool}
    (k p q m n z:ℕ) (s:NatState) (low:128≤tmp) (cap:tmp+19<R) (df:da<R) (ef:db<R) (cf:rs.length<R) (kf:k<R) (zf:z<R)
    (pa:p+m≤a.length) (tbnd:q+n≤b.length)
    (data:Directory R tmp ta tb name inv s.mem da db (a.map ParseSymbol.letter) (b.map ParseSymbol.letter) rs)
    (base:Anchor s da db tmp ta tb rs.length edit) (job:Job s p q m n k z) (running:s.mem 6=2):
    ∃ (ticks:ℕ) (d:NatState),ticks≤(NativePersistentLCE.work m rs+14)*(k+1)+1 ∧
      BEval R NativeApproximatePath.loop s ticks d ∧ d.mem 6=(if NativeApproximatePath.path edit (reads a b) k p q m n z then 1 else 0) ∧ Frame NativeApproximatePath.scratch tmp s d:=by
  induction k using Nat.strong_induction_on generalizing s p q m n z with
  | h k ih=>
    let dist:=min (min m n) (reads a b p q)
    have dm:dist ≤ m:=(Nat.min_le_left ..).trans (Nat.min_le_left ..)
    have dn:dist≤n:=(Nat.min_le_left ..).trans (Nat.min_le_right ..)
    obtain ⟨i,u,v,lookupBound,st,query,reply,jv,bit,vf⟩:=windowRead s low cap df ef cf pa tbnd data base job
    change v.mem 22=dist at reply
    have live:v.mem 6=2:=bit.trans running
    obtain ⟨alen,blen⟩:=populations rs data (by omega:1<R)
    simp only [List.length_map] at alen blen
    let choice:=act edit z k m n dist
    let x:=land p q m n k z dist v choice
    have more:=keepAnchor low vf base
    obtain ⟨j,jb,branch,xf⟩:=controls (tmp:=tmp) v jv reply more.canEdit (by omega:3<R) (by omega:p<R) (by omega:q<R)
      (by omega:m<R) (by omega:n<R) kf zf dm dn
    have tick:BEval R NativeApproximatePath.step s (1+(i+j)) x:=.seq st (.seq query branch)
    have frame:Frame NativeApproximatePath.scratch tmp s x:=vf.trans xf
    have gate:(1:Expr).small R s.mem ∧ (reg 6).small R s.mem:=⟨by change 1<R;omega,⟨Or.inl (by decide),running ▸ (by omega:2<R)⟩⟩
    have active:(1:Expr).eval s.mem<(reg 6).eval s.mem:=by change 1<s.mem 6;omega
    have eq:=answer edit (reads a b) p q m n k z
    change NativeApproximatePath.path edit (reads a b) k p q m n z=(match choice with | .halt c=>c | .move i j=>NativeApproximatePath.path edit (reads a b) (k-1) (p+(dist+i)) (q+(dist+j)) (m-(dist+i)) (n-(dist+j)) (z/3)) at eq
    cases motionEq:choice with
    | halt ok=>
      have hit:x.mem 6=(if ok then 1 else 0):=by simp [x,motionEq,land,NatState.put]
      have xbit:x.mem 6≤1:=by rw [hit];split <;>omega
      have stop:BEval R NativeApproximatePath.loop x 1 x:=.stop ⟨by change 1<R;omega,⟨Or.inl (by decide),by omega⟩⟩ (by exact xbit)
      have bound:1≤k+1:=by omega
      have wide:=Nat.mul_le_mul_left (NativePersistentLCE.work m rs+14) bound
      rw [Nat.mul_one] at wide;rw [motionEq] at eq
      exact ⟨1+(1+(i+j))+1,x,by omega,.more gate active tick stop,by rw [eq];exact hit,frame⟩
    | move a' b'=>
      obtain ⟨credit,ai,bi,pa',tb'⟩:=nextChoice edit z k m n dist a' b' dm dn motionEq
      obtain ⟨_,jobs,xb⟩:=shifted (tmp:=tmp) v jv reply (by omega:3<R) ai bi (by omega:p<R) (by omega:q<R)
        (by omega:m<R) (by omega:n<R) kf zf (by omega:dist<R)
      have eqx:x=committed (shape p q m n k z dist a' b') v:=by simp [x,motionEq,land]
      rw [←eqx] at jobs xb
      have data':=transDirectory (d:=x) _ _ _ _ _ data (fun j=>frame.heap j smallPath)
      obtain ⟨h,w,bd,back,ok,ff⟩:=ih (k-1) (by omega) _ _ _ _ _ x (by omega) (by omega) (by omega) (by omega) data' (keepAnchor low frame base) jobs (xb.trans live)
      have smaller:=monotoneRead rs (Nat.sub_le m (dist+a'))
      have mult:=Nat.mul_le_mul_right (k-1+1) (Nat.add_le_add_right smaller 14)
      have charge:NativePersistentLCE.work m rs+14+(NativePersistentLCE.work m rs+14)*(k-1+1)=(NativePersistentLCE.work m rs+14)*(k+1):=by
        rw [show k-1+1=k by omega,Nat.mul_succ];omega
      rw [motionEq] at eq
      exact ⟨1+(1+(i+j))+h,w,by omega,.more gate active tick back,by rw [eq];exact ok,frame.trans ff⟩

private theorem natPath : NativeApproximatePath.Natural:=by
  constructor
  · intro R tmp da db ta tb p q m n k z name inv a b rs edit s low cap df ef cf kf zf pa tbnd dir base job
    let u:=s.put 6 2
    have start:BEval R (.set 6 2) s 1 u:=.set (by change 2<R;omega)
    have uf:Frame NativeApproximatePath.scratch tmp s u:=regFrame s 6 2 (by decide)
    have j:Job u p q m n k z:=by obtain ⟨h1,h2,h3,h4,h5,h6⟩:=job;constructor <;>simp [u,NatState.put, *]
    have up:=transDirectory (d:=u) _ _ _ _ _ dir (fun j=>uf.heap j smallPath)
    obtain ⟨i,w,bound,done,flag,frame⟩:=drive k p q m n z u low cap df ef cf kf zf pa tbnd up (keepAnchor low uf base) j (by simp [u,NatState.put])
    have final:=uf.trans frame
    exact ⟨1+i,w,by unfold NativeApproximatePath.work;omega,.seq start done,flag,final.inp,final.out,final.mem⟩
  · have lce:=native_persistent_bounded_lce.1.2
    dsimp only [NativeApproximatePath.program,NativeApproximatePath.loop,NativeApproximatePath.step,NativeApproximatePath.stage,NativeApproximatePath.handle,choices,shift,miss,assigns,emin,Cmd.room,Expr.need]
    (repeat' first | exact lce | apply And.intro) <;>decide
private theorem nativePath (h:NativeApproximatePath.Natural):NativeApproximatePath.Physical:=by
  intro σ bits tmp da db ta tb p q m n k z name inv a b rs edit s ql cap df ef cf kf zf pa tbnd data anchor job wide P η pc c atPC code start
  obtain ⟨i,w,bound,run,ok,ip,ot,keep⟩:=h.1 _ _ _ _ _ _ _ _ _ _ _ _ name inv a b rs edit s ql cap df ef cf kf zf pa tbnd data anchor job
  obtain ⟨j,jb,endP,syn,early,charged⟩:=native_command_link NativeApproximatePath.program h.2 σ bits wide s w i run P η pc c atPC code start
  exact ⟨j,jb.trans (Nat.mul_le_mul_left _ bound),endP,(syn.mem 6 (by left;decide)).trans ok,
    syn.input.trans (ip.trans start.input.symm),syn.output.trans (ot.trans start.output.symm),
    fun k ext nr rg=>BitVec.eq_of_toNat_eq ((syn.mem k ext).trans ((keep k nr rg).trans (start.mem k ext).symm)),
    fun b hb=>(early b hb).2.2,charged⟩

theorem solution : NativeApproximatePath.Natural ∧ NativeApproximatePath.Physical ∧ NativeApproximatePath.Enumeration := by
  exact ⟨natPath,nativePath natPath,enumerate⟩
