-- Prove2me | solution 1 for DynApproxIdx.Main.native_measured_splice_repair_schedule
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T21:15:34.320135+00:00
-- url     : https://prove2.me/submissions/c61b4a99-4c75-4a82-ba88-ecc5d5ae5cdf

import Definitions.hex_fa.hex_73.Def_DynApproxIdx_Main_NativeCompanionSchedule
import Theorems.hex_22.hex_ef.Thm_DynApproxIdx_Main_native_command_link
import Theorems.hex_2b.hex_65.Thm_DynApproxIdx_Main_measured_splice_repair_schedule

open DynApproxIdx.Main DynApproxIdx.Main.RangeTree.RAM DynApproxIdx.Main.MeasuredCompanionSweep DynApproxIdx.Main.MeasuredSpliceCompanion DynApproxIdx.Main.NativeCompanionSchedule DynBrooks
open DynApproxIdx.Main.SignatureArena (cell pointer)
open DynApproxIdx.Main.RangeTree.RAM.Expr (reg)

private theorem facts {g : Layout} (ok : Valid g) :
    128 ≤ g.lo ∧ g.lo ≤ g.hi ∧ g.hi ≤ g.C ∧ g.C+32*g.hi+32 ≤ g.jobs ∧ g.jobs+(g.hi-g.lo)+1<g.R ∧ g.depthLimit+1<g.R :=
  ⟨ok.1,ok.2.1,ok.2.2.1,ok.2.2.2.1,ok.2.2.2.2.1,ok.2.2.2.2.2.1⟩
private theorem reach {g : Layout} (ok : Valid g) (p : ℕ) (h : p∈g.reachable) :
    128 ≤ p ∧ p+13 ≤ g.hi ∧ (g.original.mem p=0 ∨ g.original.mem p=1 ∧ g.original.mem (p+5)∈g.reachable ∧ g.original.mem (p+6)∈g.reachable) :=
  ok.2.2.2.2.2.2.2.2.2.2.2.2.2 p h
private theorem sourceSafe {g : Layout} (ok : Valid g) (i : ℕ) (big : 128 ≤ i) (hi : i<g.hi) : ¬allowed g i := by
  have H:=facts ok;intro h;rcases h with reg|⟨p,lo,up,h|h⟩|jobs <;> unfold base at * <;> omega
private theorem regSafe {g : Layout} (ok : Valid g) (i : ℕ) (low : i<64) (clear : i≠23 ∧ i≠24 ∧ i≠37 ∧ i≠39) : ¬allowed g i := by
  have H:=facts ok;intro h;rcases h with reg|⟨p,lo,up,h|h⟩|jobs <;> unfold base at * <;> omega
private theorem registers {g : Layout} (ok : Valid g) {s : NatState} {known : Finset ℕ} {w : MeasuredCompanionSweep.State} (im : Image g s known w) :
    s.mem 20=g.C ∧ s.mem 21=g.lo ∧ s.mem 22=g.hi ∧ s.mem 35=g.root ∧ s.mem 36=g.depthLimit ∧ s.mem 38=g.jobs := by
  have K:=ok.2.2.2.2.2.2.2
  exact ⟨(im.keep 20 (regSafe ok _ (by decide) (by decide))).trans K.1,(im.keep 21 (regSafe ok _ (by decide) (by decide))).trans K.2.1,
    (im.keep 22 (regSafe ok _ (by decide) (by decide))).trans K.2.2.1,(im.keep 35 (regSafe ok _ (by decide) (by decide))).trans K.2.2.2.1,
    (im.keep 36 (regSafe ok _ (by decide) (by decide))).trans K.2.2.2.2.1,(im.keep 38 (regSafe ok _ (by decide) (by decide))).trans K.2.2.2.2.2.1⟩

private theorem noChange (s : NatState) (r v i : ℕ) (ne : i≠r) : (s.put r v).mem i=s.mem i := by simp [NatState.put,Function.update_of_ne ne]
private theorem changed (s : NatState) (r v : ℕ) : (s.put r v).mem r=v := by simp [NatState.put]

private theorem registerWrite {g : Layout} (ok : Valid g) {s : NatState} {a : Finset ℕ} {w : MeasuredCompanionSweep.State} (im : Image g s a w)
    (r v : ℕ) (use : r=23 ∨ r=24 ∨ r=37) : Image g (s.put r v) a w := by
  have H:=facts ok
  have touched : allowed g r := Or.inl (by omega)
  refine ⟨im.input,im.output,?_,?_,?_,?_,?_⟩
  · intro j h;exact (noChange _ _ _ _ (by rintro rfl;exact h touched)).trans (im.keep _ h)
  · intro p l u;exact (noChange _ _ _ _ (by unfold base;omega)).trans (im.mark p l u)
  · intro p u;exact (noChange _ _ _ _ (by unfold base;omega)).trans (im.flag p u)
  · intro j hj;exact (noChange _ _ _ _ (by omega)).trans (im.jobs j hj)
  · exact (noChange _ _ _ _ (by omega)).trans im.ending

private theorem stamp {g : Layout} (ok : Valid g) {s : NatState} {a : Finset ℕ} {w : MeasuredCompanionSweep.State} (im : Image g s a w)
    (q : ℕ) (lo : g.lo ≤ q) (hi : q<g.hi) :
    Image g (s.put (base g.C q+19) 1) (insert q a) w := by
  have H:=facts ok
  have touched : allowed g (base g.C q+19) := Or.inr (Or.inl ⟨q,lo,hi,Or.inr rfl⟩)
  refine ⟨im.input,im.output,?_,?_,?_,?_,?_⟩
  · intro j n;exact (noChange _ _ _ _ (by rintro rfl;exact n touched)).trans (im.keep _ n)
  · intro p l u;by_cases eq : p=q
    · subst p;simp [bit,NatState.put]
    · rw [noChange _ _ _ _ (by unfold base;omega),im.mark p l u];simp [bit,eq]
  · intro p u;exact (noChange _ _ _ _ (by unfold base;omega)).trans (im.flag p u)
  · intro j hj;exact (noChange _ _ _ _ (by unfold base;omega)).trans (im.jobs j hj)
  · exact (noChange _ _ _ _ (by unfold base;omega)).trans im.ending

private theorem jobsFit {g : Layout} {w : MeasuredCompanionSweep.State} (good : ValidJobs g w) :
    w.callsRev.length ≤ g.hi-g.lo := by
  have sub : w.callsRev.toFinset ⊆ Finset.Ico g.lo g.hi := by intro x h;exact (good.2 x (List.mem_toFinset.mp h)).1
  simpa only [List.toFinset_card_of_nodup good.1,Nat.card_Ico] using Finset.card_le_card sub

private def sendJob (g : Layout) (s : NatState) (p n : ℕ) := ((s.put (g.jobs+n) p).put 39 (g.jobs+n+1)).put (base g.C p) 1
private theorem emits {g : Layout} (ok : Valid g) {s : NatState} {a : Finset ℕ} {w : MeasuredCompanionSweep.State} (im : Image g s a w)
    (q : ℕ) (lo : g.lo ≤ q) (hi : q<g.hi) (fresh : q∉w.done) (good : ValidJobs g w) :
    let next : MeasuredCompanionSweep.State:=⟨insert q w.done,q::w.callsRev⟩
    Image g (sendJob g s q w.callsRev.length) a next ∧ ValidJobs g next := by
  intro next
  have H:=facts ok
  have unique : q∉w.callsRev := fun h=>fresh (good.2 q h).2
  have valid : ValidJobs g next := ⟨List.nodup_cons.mpr ⟨unique,good.1⟩,by
    intro x h;rcases List.mem_cons.mp h with rfl|before
    · exact ⟨Finset.mem_Ico.mpr ⟨lo,hi⟩,Finset.mem_insert_self ..⟩
    · exact ⟨(good.2 x before).1,Finset.mem_insert_of_mem (good.2 x before).2⟩⟩
  have cap:=jobsFit valid
  change w.callsRev.length+1 ≤ g.hi-g.lo at cap
  have markAllowed : allowed g (base g.C q) := Or.inr (Or.inl ⟨q,lo,hi,Or.inl rfl⟩)
  have tailAllowed : allowed g (g.jobs+w.callsRev.length) := Or.inr (Or.inr (by omega))
  have regAllowed : allowed g 39 := Or.inl (Or.inr (Or.inr (Or.inr rfl)))
  let d:=sendJob g s q w.callsRev.length
  have keep (i : ℕ) (a : i≠base g.C q) (b : i≠39) (c : i≠g.jobs+w.callsRev.length) : d.mem i=s.mem i := by
    simp [d,sendJob,NatState.put,Function.update_of_ne a,Function.update_of_ne b,Function.update_of_ne c]
  refine ⟨⟨im.input,im.output,?_,?_,?_,?_,?_⟩,valid⟩
  · intro i h;exact (keep i (by rintro rfl;exact h markAllowed) (by rintro rfl;exact h regAllowed)
      (by rintro h';exact h (h' ▸ tailAllowed))).trans (im.keep i h)
  · intro p l u;exact (keep _ (by unfold base;omega) (by unfold base;omega) (by unfold base;omega)).trans (im.mark p l u)
  · intro p u;by_cases isNew : p=q
    · subst p;simp [sendJob,NatState.put,next,bit]
    · change d.mem (base g.C p)=bit (insert q w.done) p
      rw [keep _ (by unfold base;omega) (by unfold base;omega) (by unfold base;omega),im.flag p u];simp [bit,isNew]
  · intro j hj
    change j<w.callsRev.length+1 at hj
    change d.mem (g.jobs+j)=(q::w.callsRev).reverse[j]'_
    simp only [List.reverse_cons]
    by_cases earlier : j<w.callsRev.length
    · rw [List.getElem_append_left (by simpa using earlier)]
      exact (keep _ (by unfold base;omega) (by omega) (by omega)).trans (im.jobs j earlier)
    · obtain rfl : j=w.callsRev.length := by omega
      rw [List.getElem_append_right (by simp)]
      simp [d,sendJob,NatState.put,Function.update_of_ne (by unfold base;omega : g.jobs+w.callsRev.length≠base g.C q),
        Function.update_of_ne (by omega : g.jobs+w.callsRev.length≠39)]
  · simp [sendJob,NatState.put,next,Function.update_of_ne (by unfold base;omega : 39≠base g.C q),Nat.add_assoc]

private def quiet (s d : NatState) := ∀i,i<64 → i≠39 → d.mem i=s.mem i
private theorem quiet_trans {s t d : NatState} (a : quiet s t) (b : quiet t d) : quiet s d := fun i h n=>(b i h n).trans (a i h n)
private theorem quiet_refl (s : NatState) : quiet s s := by simp [quiet]
private theorem little (R : ℕ) (s : NatState) (p : ℕ) (h : p<64) (v : s.mem p<R) : (reg p).small R s.mem := ⟨Or.inl h,v⟩
private theorem setVal {R p v : ℕ} {s : NatState} {e : Expr} (fit : e.small R s.mem) (ok : e.eval s.mem=v) :
    BEval R (.set p e) s 1 (s.put p v) := by rw [←ok];exact .set fit
private theorem storeVal {R p v : ℕ} {s : NatState} {a e : Expr} (addrOK : a.small R s.mem) (big : 128 ≤ p) (ad : a.eval s.mem=p)
    (valOK : e.small R s.mem) (eq : e.eval s.mem=v) : BEval R (.store a e) s 1 (s.put p v) := by
  rw [←ad,←eq];exact .store addrOK (Or.inr (ad ▸ big)) valOK

private theorem readCell (R : ℕ) (s : NatState) (r p col v : ℕ) (lo : r<64) (addr : s.mem r=p) (big : 128 ≤ p) (cap : p+col<R)
    (val : s.mem (p+col)=v) (small : v<R) :
    (cell r col).small R s.mem ∧ (cell r col).eval s.mem=v := by
  simp [cell,pointer,Expr.eval,Expr.small,Op.nat,Outside,lo,addr,val,small];omega
private theorem bit_small (a : Finset ℕ) (p : ℕ) : bit a p ≤ 1 := by unfold bit;split <;> omega
private theorem ptr_expr {g : Layout} (ok : Valid g) {s : NatState} {a : Finset ℕ} {w : MeasuredCompanionSweep.State} (im : Image g s a w)
    (x : Expr) (q : ℕ) (fit : x.small g.R s.mem) (value : x.eval s.mem=q) :
    (ptr x).small g.R s.mem ∧ (ptr x).eval s.mem=base g.C q := by
  have C:=(registers ok im).1;have H:=facts ok
  exact ⟨⟨little _ _ _ (by decide) (by omega),by change (32<g.R) ∧ x.small g.R s.mem;exact ⟨by omega,fit⟩⟩,
    by change s.mem 20+32*x.eval s.mem=g.C+32*q;rw [C,value]⟩

private theorem ask_run {g : Layout} (ok : Valid g) (x : Expr) {q : ℕ} {s : NatState} {a : Finset ℕ} {w : MeasuredCompanionSweep.State}
    (im : Image g s a w) (value : x.eval s.mem=q) (fit : x.small g.R s.mem) (qfit : q<g.hi) :
    ∃ k d,BEval g.R (askCmd x) s k d ∧ k ≤ 2 ∧ quiet s d ∧ Image g d (ask g.lo q a) w := by
  have H:=facts ok
  have lo:=(registers ok im).2.1
  have cmp : x.small g.R s.mem ∧ (reg 21).small g.R s.mem := ⟨fit,little _ _ _ (by decide) (by omega)⟩
  have rlo : (reg 21).eval s.mem=g.lo := lo
  by_cases earlier : q<g.lo
  · have lt : x.eval s.mem<(reg 21).eval s.mem := by rw [value,rlo];omega
    exact ⟨_,s,.yes cmp lt (.skip _),by decide,quiet_refl s,by simpa [ask,show ¬g.lo ≤ q by omega] using im⟩
  · obtain ⟨expr,eq⟩:=ptr_expr ok im x q fit value
    have pe : (ptr x+19).eval s.mem=base g.C q+19 := by change (ptr x).eval s.mem+19=_;rw [eq]
    have write : BEval g.R (.store (ptr x+19) 1) s 1 (s.put (base g.C q+19) 1) :=
      storeVal ⟨expr,by change 19<g.R;omega⟩ (by unfold base;omega) pe (by change 1<g.R;omega) rfl
    have ge : (reg 21).eval s.mem ≤ x.eval s.mem := by rw [rlo,value];omega
    refine ⟨_,_,.no cmp ge write,by decide,fun i hi _=>noChange _ _ _ _ (by unfold base;omega),?_⟩
    rw [ask,if_pos (show g.lo ≤ q by omega)]
    exact stamp ok im q (by omega) qfit

private theorem regMark {g : Layout} (ok : Valid g) {s : NatState} {a : Finset ℕ} {w : MeasuredCompanionSweep.State}
    (im : Image g s a w) (p : ℕ) (range : g.lo ≤ p ∧ p<g.hi) (dst : s.mem 24=base g.C p) :
    (cell 24 19).small g.R s.mem ∧ (cell 24 19).eval s.mem=bit a p := by
  have H:=facts ok
  exact readCell _ s 24 _ 19 _ (by decide) dst (by unfold base;omega) (by unfold base;omega) (im.mark p range.1 range.2) (by have b:=bit_small a p;omega)
private theorem sourceRead {g : Layout} (ok : Valid g) {s : NatState} {a : Finset ℕ} {w : MeasuredCompanionSweep.State}
    (im : Image g s a w) (p col v : ℕ) (reachP : p∈g.reachable) (cc : col ≤ 12) (src : s.mem 23=p)
    (val : g.original.mem (p+col)=v) (fit : v<g.R) :
    (cell 23 col).small g.R s.mem ∧ (cell 23 col).eval s.mem=v := by
  have A:=reach ok p reachP;have H:=facts ok
  exact readCell _ _ 23 p col v (by decide) src A.1 (by omega) ((im.keep _ (sourceSafe ok _ (by omega) (by omega))).trans val) fit
private theorem grow_run {g : Layout} (ok : Valid g) {s : NatState} {a : Finset ℕ} {w : MeasuredCompanionSweep.State}
    (im : Image g s a w) (p : ℕ) (range : g.lo ≤ p ∧ p<g.hi) (src : s.mem 23=p) (dst : s.mem 24=base g.C p)
    (region : a ⊆ g.reachable) :
    ∃ k d,BEval g.R growCmd s k d ∧ k ≤ 6 ∧ quiet s d ∧ Image g d (grow g.original.mem g.lo p a) w := by
  have H:=facts ok
  have zero : (Expr.lit 0).small g.R s.mem := by change 0<g.R;omega
  have marker:=regMark ok im p range dst
  by_cases seen : p∈a
  · have reachP:=region seen
    have marked : (Expr.lit 0).eval s.mem<(cell 24 19).eval s.mem := by rw [marker.2];change 0<bit a p;simp [bit,seen]
    obtain ⟨_,_,sh⟩:=reach ok p reachP
    rcases sh with leaf|⟨internal,lc,rc⟩
    · have tag:=sourceRead ok im p 0 0 reachP (by decide) src (by simpa using leaf) (by omega)
      have off : (cell 23 0).eval s.mem ≤ (Expr.lit 0).eval s.mem := by rw [tag.2];rfl
      exact ⟨_,_,.yes ⟨zero,marker.1⟩ marked (.no ⟨zero,tag.1⟩ off (.skip _)),by decide,quiet_refl s,by simpa [grow,leaf] using im⟩
    · have tag:=sourceRead ok im p 0 1 reachP (by decide) src (by simpa using internal) (by omega)
      have on : (Expr.lit 0).eval s.mem<(cell 23 0).eval s.mem := by rw [tag.2];change 0<1;decide
      have lpos:=reach ok _ lc;have rpos:=reach ok _ rc
      have lv:=sourceRead ok im p 5 _ reachP (by decide) src rfl (by omega : g.original.mem (p+5)<g.R)
      obtain ⟨k,b,audit,cost,frame,bimage⟩:=ask_run ok (cell 23 5) im lv.2 lv.1 (by omega)
      have rv:=sourceRead ok bimage p 6 _ reachP (by decide) ((frame 23 (by decide) (by decide)).trans src) rfl (by omega : g.original.mem (p+6)<g.R)
      obtain ⟨j,d,done,work,back,dimage⟩:=ask_run ok (cell 23 6) bimage rv.2 rv.1 (by omega)
      exact ⟨_,d,.yes ⟨zero,marker.1⟩ marked (.yes ⟨zero,tag.1⟩ on (.seq audit done)),by omega,
        quiet_trans frame back,by simpa [grow,seen,internal] using dimage⟩
  · have off : (cell 24 19).eval s.mem ≤ (Expr.lit 0).eval s.mem := by rw [marker.2];change bit a p ≤ 0;simp [bit,seen]
    exact ⟨_,_,.no ⟨zero,marker.1⟩ off (.skip _),by decide,quiet_refl s,by simpa [grow,seen] using im⟩

private theorem emit_run {g : Layout} (ok : Valid g) {s : NatState} {a : Finset ℕ} {w : MeasuredCompanionSweep.State} (im : Image g s a w)
    (p : ℕ) (range : g.lo ≤ p ∧ p<g.hi) (src : s.mem 23=p) (dst : s.mem 24=base g.C p) (fresh : p∉w.done) (good : ValidJobs g w) :
    let next : MeasuredCompanionSweep.State:=⟨insert p w.done,p::w.callsRev⟩
    ∃ d,BEval g.R emitJob s 3 d ∧ quiet s d ∧ Image g d a next ∧ ValidJobs g next := by
  intro next
  have H:=facts ok
  have bound:=jobsFit good
  let n:=w.callsRev.length
  let u:=s.put (g.jobs+n) p
  let v:=u.put 39 (g.jobs+n+1)
  have tail : s.mem 39=g.jobs+n := im.ending
  have st : BEval g.R (.store (reg 39) (reg 23)) s 1 u := storeVal (little _ _ _ (by decide) (by dsimp [n] at tail;omega))
    (by omega) tail (little _ _ _ (by decide) (by omega)) src
  have oldEnd : u.mem 39=g.jobs+n := (noChange _ _ _ _ (by omega)).trans tail
  have bump : BEval g.R (.set 39 (reg 39+1)) u 1 v := setVal ⟨little _ _ _ (by decide) (by dsimp [n] at oldEnd;omega),
    by change 1<g.R;omega⟩ (by change u.mem 39+1=_;rw [oldEnd])
  have vdest : v.mem 24=base g.C p := by simp [v,u,NatState.put,Function.update_of_ne (by omega : 24≠g.jobs+n),dst]
  have put : BEval g.R (.store (reg 24) 1) v 1 (sendJob g s p n) := storeVal (little _ _ _ (by decide) (by unfold base at vdest;omega))
    (by unfold base;omega) vdest (by change 1<g.R;omega) rfl
  refine ⟨_,.seq st (.seq bump put),?_,emits ok im p range.1 range.2 fresh good⟩
  intro i low ne
  simp [sendJob,NatState.put,Function.update_of_ne ne,Function.update_of_ne (by unfold base;omega : i≠base g.C p),Function.update_of_ne (by omega : i≠g.jobs+n)]

private theorem reachedBit {g : Layout} (ok : Valid g) {s : NatState} {a : Finset ℕ} {w : MeasuredCompanionSweep.State}
    (im : Image g s a w) (p col : ℕ) (atP : p∈g.reachable) (cc : col ≤ 12) (here : s.mem 23=p)
    (valid : g.original.mem (p+col)∈g.reachable) :
    (active col).small g.R s.mem ∧ (active col).eval s.mem=bit w.done (g.original.mem (p+col)) := by
  let q:=g.original.mem (p+col)
  have H:=facts ok
  have r:=reach ok q valid
  have rd:=sourceRead ok im p col q atP cc here rfl (by omega)
  obtain ⟨fc,ec⟩:=ptr_expr ok im _ q rd.1 rd.2
  have flag:=im.flag q (by omega)
  have old:=bit_small w.done q
  exact ⟨⟨fc,Or.inr (by rw [ec];unfold base;omega),by rw [ec,flag];omega⟩,by change s.mem ((ptr (cell 23 col)).eval s.mem)=_;rw [ec,flag]⟩

private theorem cmp_on (s : NatState) (x : Expr) (ys : Finset ℕ) (p : ℕ) (eq : x.eval s.mem=bit ys p) (inside : p∈ys) :
    (Expr.lit 0).eval s.mem<x.eval s.mem := by rw [eq];change 0<bit ys p;simp [bit,inside]
private theorem cmp_off (s : NatState) (x : Expr) (ys : Finset ℕ) (p : ℕ) (eq : x.eval s.mem=bit ys p) (outside : p∉ys) :
    x.eval s.mem ≤ (Expr.lit 0).eval s.mem := by rw [eq];change bit ys p ≤ 0;simp [bit,outside]

private theorem fill_run {g : Layout} (ok : Valid g) {s : NatState} {a : Finset ℕ} {w : MeasuredCompanionSweep.State}
    (im : Image g s a w) (p : ℕ) (range : g.lo ≤ p ∧ p<g.hi) (src : s.mem 23=p) (dst : s.mem 24=base g.C p)
    (region : a ⊆ g.reachable) (good : ValidJobs g w) :
    let next:=fill g.original.mem a p w
    ∃ k d,BEval g.R fillCmd s k d ∧ k ≤ 8 ∧ quiet s d ∧ Image g d a next ∧ ValidJobs g next := by
  intro next
  have H:=facts ok
  have zero : (Expr.lit 0).small g.R s.mem := by change 0<g.R;omega
  have mark:=regMark ok im p range dst
  by_cases seen : p∈a
  · have pm:=cmp_on _ _ _ _ mark.2 seen
    have pr:=reach ok p (region seen)
    have flag:=readCell g.R s 24 (base g.C p) 0 (bit w.done p) (by decide) dst (by unfold base;omega) (by unfold base;omega)
      (by simpa only [Nat.add_zero] using im.flag p range.2) (by have z:=bit_small w.done p;omega)
    by_cases already : p∈w.done
    · have pd:=cmp_on _ _ _ _ flag.2 already
      have same : next=w := by simp [next,fill,already]
      exact ⟨_,s,.yes ⟨zero,mark.1⟩ pm (.yes ⟨zero,flag.1⟩ pd (.skip _)),by decide,quiet_refl s,same ▸ im,same ▸ good⟩
    · have pd:=cmp_off _ _ _ _ flag.2 already
      obtain ⟨d,send,frame,records,newGood⟩:=emit_run ok im p range src dst already good
      rcases pr.2.2 with leaf|⟨internal,lc,rc⟩
      · have val:=sourceRead ok im p 0 0 (region seen) (by decide) src (by simpa using leaf) (by omega)
        have off : (cell 23 0).eval s.mem ≤ (Expr.lit 0).eval s.mem := by rw [val.2];rfl
        have eq : next=⟨insert p w.done,p::w.callsRev⟩ := by simp [next,fill,seen,already,leaf]
        exact ⟨_,d,.yes ⟨zero,mark.1⟩ pm (.no ⟨zero,flag.1⟩ pd (.no ⟨zero,val.1⟩ off send)),by decide,frame,eq ▸ records,eq ▸ newGood⟩
      · have val:=sourceRead ok im p 0 1 (region seen) (by decide) src (by simpa using internal) (by omega)
        have on : (Expr.lit 0).eval s.mem<(cell 23 0).eval s.mem := by rw [val.2];change 0<1;decide
        have left:=reachedBit ok im p 5 (region seen) (by decide) src lc
        by_cases l : g.original.mem (p+5)∈w.done
        · have yl:=cmp_on _ _ _ _ left.2 l
          have right:=reachedBit ok im p 6 (region seen) (by decide) src rc
          by_cases r : g.original.mem (p+6)∈w.done
          · have yr:=cmp_on _ _ _ _ right.2 r
            have eq : next=⟨insert p w.done,p::w.callsRev⟩ := by simp [next,fill,seen,already,l,r]
            exact ⟨_,d,.yes ⟨zero,mark.1⟩ pm (.no ⟨zero,flag.1⟩ pd (.yes ⟨zero,val.1⟩ on (.yes ⟨zero,left.1⟩ yl (.yes ⟨zero,right.1⟩ yr send)))),
              by decide,frame,eq ▸ records,eq ▸ newGood⟩
          · have nr:=cmp_off _ _ _ _ right.2 r
            have eq : next=w := by simp [next,fill,internal,r]
            exact ⟨_,s,.yes ⟨zero,mark.1⟩ pm (.no ⟨zero,flag.1⟩ pd (.yes ⟨zero,val.1⟩ on (.yes ⟨zero,left.1⟩ yl (.no ⟨zero,right.1⟩ nr (.skip _))))),
              by decide,quiet_refl s,eq ▸ im,eq ▸ good⟩
        · have nl:=cmp_off _ _ _ _ left.2 l
          have eq : next=w := by simp [next,fill,internal,l]
          exact ⟨_,s,.yes ⟨zero,mark.1⟩ pm (.no ⟨zero,flag.1⟩ pd (.yes ⟨zero,val.1⟩ on (.no ⟨zero,left.1⟩ nl (.skip _)))),
            by decide,quiet_refl s,eq ▸ im,eq ▸ good⟩
  · have stop:=cmp_off _ _ _ _ mark.2 seen
    have eq : next=w := by simp [next,fill,seen]
    exact ⟨_,s,.no ⟨zero,mark.1⟩ stop (.skip _),by decide,quiet_refl s,eq ▸ im,eq ▸ good⟩

private abbrev Model := Finset ℕ × MeasuredCompanionSweep.State
private def Live (g : Layout) (s : NatState) (x : Model) := Image g s x.1 x.2 ∧ x.1 ⊆ g.reachable ∧ ValidJobs g x.2
private def wordStep (upward : Bool) := if upward then fillCmd else growCmd
private def stepModel (g : Layout) (upward : Bool) (p : ℕ) (x : Model) : Model :=
  if upward then (x.1,fill g.original.mem x.1 p x.2) else (grow g.original.mem g.lo p x.1,x.2)
private def passModel (g : Layout) (upward : Bool) := sweep (stepModel g upward) g.lo (g.hi-g.lo)
private def limitExpr (upward : Bool) := if upward then reg 36+1 else reg 36
private def limitOf (g : Layout) (upward : Bool) := if upward then g.depthLimit+1 else g.depthLimit
private def stepBody (upward : Bool) := Cmd.seq (.set 24 (ptr (reg 23))) (.seq (wordStep upward) (.set 23 (reg 23+1)))
private def scanLoop (upward : Bool) := Cmd.whileLt (reg 23) (reg 22) (stepBody upward)
private def runLoop (upward : Bool) := Cmd.whileLt (reg 37) (limitExpr upward)
  (.seq (scanCmd (wordStep upward)) (.set 37 (reg 37+1)))

private theorem rebuilt {g : Layout} (ok : Valid g) {x : Model} {s : NatState} (life : Live g s x) (r v : ℕ) (hw : r=23 ∨ r=24 ∨ r=37) :
    Live g (s.put r v) x := ⟨registerWrite ok life.1 r v hw,life.2⟩

private theorem nextReach {g : Layout} (ok : Valid g) (p : ℕ) (a : Finset ℕ) (sub : a ⊆ g.reachable) :
    grow g.original.mem g.lo p a ⊆ g.reachable := by
  unfold grow;split
  next v=>
    rcases (reach ok p (sub v.1)).2.2 with leaf|⟨_,l,r⟩
    · exact False.elim (v.2 leaf)
    · have insertReach (k : ℕ) (s : Finset ℕ) (hk : k∈g.reachable) (hs : s ⊆ g.reachable) : ask g.lo k s ⊆ g.reachable := by
        unfold ask;split <;> first | exact Finset.insert_subset hk hs | exact hs
      exact insertReach _ _ r (insertReach _ _ l sub)
  next=>exact sub

private theorem run_one {g : Layout} (ok : Valid g) (dir : Bool) {s : NatState} {x : Model} (live : Live g s x)
    (p : ℕ) (range : g.lo ≤ p ∧ p<g.hi) (src : s.mem 23=p) (dst : s.mem 24=base g.C p) :
    ∃ k d,BEval g.R (wordStep dir) s k d ∧ k ≤ 8 ∧ quiet s d ∧ Live g d (stepModel g dir p x) := by
  cases dir
  · obtain ⟨k,d,work,cost,f,img⟩:=grow_run ok live.1 p range src dst live.2.1
    exact ⟨k,d,work,by omega,f,img,nextReach ok p x.1 live.2.1,live.2.2⟩
  · obtain ⟨k,d,work,cost,f,img,next⟩:=fill_run ok live.1 p range src dst live.2.1 live.2.2
    exact ⟨k,d,work,cost,f,img,live.2.1,next⟩

private theorem walk {g : Layout} (ok : Valid g) (dir : Bool) (n i : ℕ) (s : NatState) (x : Model)
    (live : Live g s x) (lo : g.lo ≤ i) (remain : i+n=g.hi) (atI : s.mem 23=i) :
    ∃ k d,BEval g.R (scanLoop dir) s k d ∧ k ≤ 11*n+1 ∧ d.mem 37=s.mem 37 ∧ Live g d (sweep (stepModel g dir) i n x) := by
  induction n generalizing i s x with
  | zero=>
    have H:=facts ok;have stop:=(registers ok live.1).2.2.1
    have test : (reg 22).eval s.mem ≤ (reg 23).eval s.mem := by change s.mem 22 ≤ s.mem 23;omega
    exact ⟨_,s,.stop ⟨little _ _ _ (by decide) (by omega),little _ _ _ (by decide) (by omega)⟩ test,by decide,rfl,live⟩
  | succ n ih=>
    have H:=facts ok;have stop:=(registers ok live.1).2.2.1
    have test : (reg 23).eval s.mem<(reg 22).eval s.mem := by change s.mem 23<s.mem 22;omega
    have condition : (reg 23).small g.R s.mem ∧ (reg 22).small g.R s.mem := ⟨little _ _ _ (by decide) (by omega),little _ _ _ (by decide) (by omega)⟩
    have addr:=ptr_expr ok live.1 (reg 23) i condition.1 atI
    let a:=s.put 24 (base g.C i)
    have point : BEval g.R (.set 24 (ptr (reg 23))) s 1 a := setVal addr.1 addr.2
    obtain ⟨k,b,work,cost,frame,next⟩:=run_one ok dir (s:=a) (rebuilt ok live 24 (base g.C i) (by simp)) i ⟨lo,by omega⟩
      ((noChange s 24 _ 23 (by decide)).trans atI) (changed s 24 _)
    have remained : b.mem 23=i := (frame 23 (by decide) (by decide)).trans (by simp [a,NatState.put,atI])
    let c:=b.put 23 (i+1)
    have bump : BEval g.R (.set 23 (reg 23+1)) b 1 c := setVal
      ⟨little _ _ _ (by decide) (by omega),by change 1<g.R;omega⟩ (by change b.mem 23+1=i+1;rw [remained])
    obtain ⟨j,d,done,tail,persist,out⟩:=ih (i+1) c (stepModel g dir i x) (rebuilt ok next 23 _ (by simp)) (by omega) (by omega) (by simp [c,NatState.put])
    have loop : BEval g.R (scanLoop dir) s (1+(1+(k+1))+j) d := .more condition test (.seq point (.seq work bump)) done
    exact ⟨_,d,loop,by omega,persist.trans ((noChange _ _ _ _ (by decide)).trans ((frame 37 (by decide) (by decide)).trans (noChange _ _ _ _ (by decide)))),out⟩

private theorem run_scan {g : Layout} (ok : Valid g) (dir : Bool) (s : NatState) (x : Model) (live : Live g s x) :
    ∃ k d,BEval g.R (scanCmd (wordStep dir)) s k d ∧ k ≤ 11*(g.hi-g.lo)+2 ∧ d.mem 37=s.mem 37 ∧ Live g d (passModel g dir x) := by
  have H:=facts ok;have start:=(registers ok live.1).2.1
  let a:=s.put 23 g.lo
  have init : BEval g.R (.set 23 (reg 21)) s 1 a := setVal (little _ _ _ (by decide) (by omega)) start
  obtain ⟨j,d,work,cost,kept,final⟩:=walk ok dir (g.hi-g.lo) g.lo a x (rebuilt ok live 23 _ (by simp)) (by omega) (by omega) (by simp [a,NatState.put])
  exact ⟨_,d,.seq init work,by omega,kept.trans (noChange _ _ _ _ (by decide)),final⟩

private theorem limit_ok {g : Layout} (ok : Valid g) (dir : Bool) {s : NatState} {x : Model} (live : Live g s x) :
    (limitExpr dir).small g.R s.mem ∧ (limitExpr dir).eval s.mem=limitOf g dir ∧ limitOf g dir<g.R := by
  have H:=facts ok;have n:=(registers ok live.1).2.2.2.2.1
  have digit:=little g.R s 36 (by decide) (by omega)
  cases dir
  · exact ⟨digit,n,by change g.depthLimit<g.R;omega⟩
  · exact ⟨⟨digit,by change 1<g.R;omega⟩,by change s.mem 36+1=_;rw [n];rfl,H.2.2.2.2.2⟩

private theorem headLoop {g : Layout} (ok : Valid g) (dir : Bool) (n i : ℕ) (s : NatState) (x : Model)
    (live : Live g s x) (remain : i+n=limitOf g dir) (idx : s.mem 37=i) :
    ∃ k d,BEval g.R (runLoop dir) s k d ∧ k ≤ n*(11*(g.hi-g.lo)+4)+1 ∧ Live g d (rounds (passModel g dir) n x) := by
  induction n generalizing i s x with
  | zero=>
    have limit:=limit_ok ok dir live
    have ge : (limitExpr dir).eval s.mem ≤ (reg 37).eval s.mem := by rw [limit.2.1];change _ ≤ s.mem 37;omega
    exact ⟨_,s,.stop ⟨little _ _ _ (by decide) (by omega),limit.1⟩ ge,by simp,live⟩
  | succ n ih=>
    have H:=facts ok;have z:=limit_ok ok dir live
    have ch : (reg 37).small g.R s.mem ∧ (limitExpr dir).small g.R s.mem := ⟨little _ _ _ (by decide) (by omega),z.1⟩
    have lt : (reg 37).eval s.mem<(limitExpr dir).eval s.mem := by rw [z.2.1];change s.mem 37<_;omega
    obtain ⟨j,a,scan,cost,kept,after⟩:=run_scan ok dir s x live
    let b:=a.put 37 (i+1)
    have bump : BEval g.R (.set 37 (reg 37+1)) a 1 b := setVal
      ⟨little _ _ _ (by decide) (by omega),by change 1<g.R;omega⟩ (by change a.mem 37+1=i+1;rw [kept,idx])
    obtain ⟨k,d,exec,time,final⟩:=ih (i+1) b (passModel g dir x) (rebuilt ok after 37 _ (by simp)) (by omega) (by simp [b,NatState.put])
    have total : BEval g.R (runLoop dir) s (1+(j+1)+k) d := .more ch lt (.seq scan bump) exec
    have roll {α : Type} (f : α→α) (n : ℕ) (v : α) : rounds f (n+1) v=rounds f n (f v) := by
      induction n with | zero=>rfl | succ n ih=>exact congrArg f ih
    exact ⟨_,d,total,by rw [Nat.succ_mul];omega,by rwa [roll]⟩

private theorem run_rounds {g : Layout} (ok : Valid g) (dir : Bool) (s : NatState) (x : Model) (live : Live g s x) :
    ∃ n d,BEval g.R (roundsCmd (limitExpr dir) (wordStep dir)) s n d ∧ n ≤ limitOf g dir*(11*(g.hi-g.lo)+4)+2 ∧
      Live g d (rounds (passModel g dir) (limitOf g dir) x) := by
  have H:=facts ok;let a:=s.put 37 0
  have reset : BEval g.R (.set 37 0) s 1 a := .set (by change 0<g.R;omega)
  obtain ⟨n,d,work,cost,final⟩:=headLoop ok dir (limitOf g dir) 0 a x (rebuilt ok live 37 _ (by simp)) (by omega) (by simp [a,NatState.put])
  exact ⟨_,d,.seq reset work,by omega,final⟩

private theorem down_model (g : Layout) (i n : ℕ) (a : Finset ℕ) (s : MeasuredCompanionSweep.State) :
    sweep (stepModel g false) i n (a,s)=(sweep (grow g.original.mem g.lo) i n a,s) := by
  induction n generalizing i a with | zero=>rfl | succ n ih=>exact ih (i+1) _
private theorem up_model (g : Layout) (i n : ℕ) (a : Finset ℕ) (s : MeasuredCompanionSweep.State) :
    sweep (stepModel g true) i n (a,s)=(a,sweep (fill g.original.mem a) i n s) := by
  induction n generalizing i s with | zero=>rfl | succ n ih=>exact ih (i+1) _
private theorem down_all (g : Layout) (n : ℕ) (a : Finset ℕ) (s : MeasuredCompanionSweep.State) :
    rounds (passModel g false) n (a,s)=(rounds (down g.original.mem g.lo g.hi) n a,s) := by
  induction n with
  | zero=>rfl
  | succ n ih=>change passModel g false (rounds (passModel g false) n (a,s))=_;rw [ih];exact down_model g _ _ _ _
private theorem up_all (g : Layout) (n : ℕ) (a : Finset ℕ) (s : MeasuredCompanionSweep.State) :
    rounds (passModel g true) n (a,s)=(a,rounds (up g.original.mem g.lo g.hi a) n s) := by
  induction n with
  | zero=>rfl
  | succ n ih=>change passModel g true (rounds (passModel g true) n (a,s))=_;rw [ih];exact up_model g _ _ _ _

private theorem schedule_run (g : Layout) (old : Finset ℕ) (s : NatState) (ok : Valid g) (start : Image g s ∅ ⟨old,[]⟩) :
    ∃ k d,BEval g.R NativeCompanionSchedule.program s k d ∧ k ≤ (2*g.depthLimit+1)*(11*(g.hi-g.lo)+4)+6 ∧
      Image g d (demands g.original.mem g.lo g.hi g.root g.depthLimit) (repair g.original.mem g.lo g.hi g.root g.depthLimit old) := by
  have H:=facts ok
  have belongs:=ok.2.2.2.2.2.2.1
  have root:=reach ok _ belongs
  have r35:=(registers ok start).2.2.2.1
  obtain ⟨k,a,mark,initCost,_,new⟩:=ask_run ok (reg 35) start r35 (little _ _ _ (by decide) (by omega)) (by omega)
  let initial : Model:=(ask g.lo g.root ∅,⟨old,[]⟩)
  have region : initial.1 ⊆ g.reachable := by dsimp [initial];unfold ask;split <;> simp [belongs]
  have legit : Live g a initial := ⟨new,region,by simp [initial,ValidJobs]⟩
  obtain ⟨j,b,growWork,downCost,downEnd⟩:=run_rounds ok false a initial legit
  change Live g b (rounds (passModel g false) g.depthLimit (ask g.lo g.root ∅,⟨old,[]⟩)) at downEnd
  rw [down_all] at downEnd
  let keys:=demands g.original.mem g.lo g.hi g.root g.depthLimit
  change Live g b (keys,⟨old,[]⟩) at downEnd
  obtain ⟨n,d,emit,upCost,done⟩:=run_rounds ok true b (keys,⟨old,[]⟩) downEnd
  change Live g d (rounds (passModel g true) (g.depthLimit+1) (keys,⟨old,[]⟩)) at done
  rw [up_all] at done
  refine ⟨_,d,.seq mark (.seq growWork emit),?_,done.1⟩
  change j ≤ g.depthLimit*(11*(g.hi-g.lo)+4)+2 at downCost
  change n ≤ (g.depthLimit+1)*(11*(g.hi-g.lo)+4)+2 at upCost
  rw [Nat.add_mul,Nat.one_mul] at upCost;rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc];omega

private theorem schedule_room : NativeCompanionSchedule.program.room := by
  unfold NativeCompanionSchedule.program roundsCmd scanCmd fillCmd growCmd emitJob askCmd active ptr
  dsimp [cell,pointer,Cmd.room,Expr.need]
  (repeat' apply And.intro) <;> decide

private theorem physical (g : Layout) (old : Finset ℕ) (s : NatState) (ok : Valid g) (start : Image g s ∅ ⟨old,[]⟩)
    (σ w : ℕ) (scale : g.R=cap σ) (wide : 8*(NativeCompanionSchedule.program.degree+1)*Nat.clog 2 (σ+3) ≤ w)
    (P : Program) (ω : ℕ→BitVec w) (pc : ℕ) (c : Config w) (entry : c.pc=pc) (code : At P pc (NativeCompanionSchedule.program.emit.code pc))
    (matchIn : Matches s (view c)) :
    let calls:=(repair g.original.mem g.lo g.hi g.root g.depthLimit old).callsRev.reverse
    ∃ steps,steps ≤ (NativeCompanionSchedule.program.emit.size+2)*((2*g.depthLimit+1)*(11*(g.hi-g.lo)+4)+6) ∧ let out:=run P ω c steps
      out.pc=pc+NativeCompanionSchedule.program.emit.size ∧ (out.mem 39).toNat=g.jobs+calls.length ∧
      (∀ j (idx : j<calls.length),(out.mem (g.jobs+j)).toNat=calls[j]) ∧ out.input=c.input ∧ out.output=c.output ∧
      (∀ j,Outside 64 j → ¬allowed g j → out.mem j=c.mem j) ∧
      (∀ i,i<steps → ¬IsCompleted P (run P ω c i)) ∧ ∀ i ≤ steps,(run P ω c i).coinPos=c.coinPos := by
  obtain ⟨k,d,work,cost,endState⟩:=schedule_run g old s ok start
  rw [scale] at work
  obtain ⟨steps,time,finish,matched,progress,coins⟩:=native_command_link _ schedule_room σ w wide s d k work P ω pc c entry code matchIn
  have H:=facts ok
  refine ⟨steps,time.trans (Nat.mul_le_mul_left _ cost),finish,?_,?_,matched.input.trans (endState.input.trans (start.input.symm.trans matchIn.input.symm)),
    matched.output.trans (endState.output.trans (start.output.symm.trans matchIn.output.symm)),?_,
    fun i hi=>(progress i hi).2.2,fun i hi=>(coins i hi).1⟩
  · simp only [List.length_reverse];exact (matched.mem 39 (Or.inl (by decide))).trans endState.ending
  · intro j idx;apply (matched.mem (g.jobs+j) (Or.inr (by omega))).trans
    exact endState.jobs j (by simpa only [List.length_reverse] using idx)
  · intro j ext h;apply BitVec.eq_of_toNat_eq
    exact (matched.mem j ext).trans ((endState.keep j h).trans ((start.keep j h).symm.trans (matchIn.mem j ext).symm))

private theorem reachable_nodes (B R top : ℕ) (m : ℕ→ℕ) (p : ℕ) (t : SignatureArena.Bin) (heap : SignatureArena.placed B R top m p t) :
    ∀ q∈nodes m p t,128 ≤ q ∧ q+13 ≤ top ∧ (m q=0 ∨ m q=1 ∧ m (q+5)∈nodes m p t ∧ m (q+6)∈nodes m p t) := by
  have self (j : ℕ) (t : SignatureArena.Bin) : j∈nodes m j t := by cases t <;> simp [nodes]
  induction t generalizing p with
  | tip k n=>
    intro q h;obtain rfl : q=p := by simpa [nodes] using h
    exact ⟨heap.1,heap.2.1,Or.inl (heap.2.2.1 0)⟩
  | fork ar a b ia ib=>
    intro q h;simp only [nodes,Finset.mem_insert,Finset.mem_union] at h ⊢
    rcases h with rfl|left|right
    · exact ⟨heap.1,heap.2.1,Or.inr ⟨heap.2.2.1 0,Or.inr (Or.inl (self ..)),Or.inr (Or.inr (self ..))⟩⟩
    · obtain ⟨lo,cap,leaf|⟨fork,l,r⟩⟩:=ia _ heap.2.2.2.1 q left
      · exact ⟨lo,cap,Or.inl leaf⟩
      · exact ⟨lo,cap,Or.inr ⟨fork,Or.inr (Or.inl l),Or.inr (Or.inl r)⟩⟩
    · obtain ⟨lo,cap,leaf|⟨fork,l,r⟩⟩:=ib _ heap.2.2.2.2 q right
      · exact ⟨lo,cap,Or.inl leaf⟩
      · exact ⟨lo,cap,Or.inr ⟨fork,Or.inr (Or.inr l),Or.inr (Or.inr r)⟩⟩

theorem solution (g : Layout) (old : Finset ℕ) :
    NativeCompanionSchedule.program.room ∧
    (∀ s,Valid g → Image g s ∅ ⟨old,[]⟩ →
      ∃ k d,BEval g.R NativeCompanionSchedule.program s k d ∧ k ≤ (2*g.depthLimit+1)*(11*(g.hi-g.lo)+4)+6 ∧
        Image g d (demands g.original.mem g.lo g.hi g.root g.depthLimit) (repair g.original.mem g.lo g.hi g.root g.depthLimit old)) ∧
    (∀ (s : NatState),Valid g → Image g s ∅ ⟨old,[]⟩ →
      ∀ (σ w : ℕ),g.R=cap σ → 8*(NativeCompanionSchedule.program.degree+1)*Nat.clog 2 (σ+3) ≤ w →
      ∀ (P : Program) (ω : ℕ→BitVec w) (pc : ℕ) (c : Config w),c.pc=pc → At P pc (NativeCompanionSchedule.program.emit.code pc) → Matches s (view c) →
        let calls:=(repair g.original.mem g.lo g.hi g.root g.depthLimit old).callsRev.reverse
        ∃ steps,steps ≤ (NativeCompanionSchedule.program.emit.size+2)*((2*g.depthLimit+1)*(11*(g.hi-g.lo)+4)+6) ∧ let out:=run P ω c steps
          out.pc=pc+NativeCompanionSchedule.program.emit.size ∧ (out.mem 39).toNat=g.jobs+calls.length ∧
          (∀ j (idx : j<calls.length),(out.mem (g.jobs+j)).toNat=calls[j]) ∧ out.input=c.input ∧ out.output=c.output ∧
          (∀ j,Outside 64 j → ¬allowed g j → out.mem j=c.mem j) ∧
          (∀ i,i<steps → ¬IsCompleted P (run P ω c i)) ∧ ∀ i ≤ steps,(run P ω c i).coinPos=c.coinPos) ∧
    ∀ B (t : SignatureArena.Bin),SignatureArena.placed B g.R g.hi g.original.mem g.root t →
      (∀ q∈nodes g.original.mem g.root t,128 ≤ q ∧ q+13 ≤ g.hi ∧ (g.original.mem q=0 ∨ g.original.mem q=1 ∧
        g.original.mem (q+5)∈nodes g.original.mem g.root t ∧ g.original.mem (q+6)∈nodes g.original.mem g.root t)) ∧
      (g.lo ≤ g.hi → previous g.original.mem g.lo old g.root t → depth t ≤ g.depthLimit →
        let a:=demands g.original.mem g.lo g.hi g.root g.depthLimit
        let d:=repair g.original.mem g.lo g.hi g.root g.depthLimit old
        g.root∈d.done ∧ a ⊆ nodes g.original.mem g.root t ∧ Legal g.original.mem g.lo g.hi a old d.callsRev.reverse d.done ∧
        d.callsRev.Nodup ∧ d.callsRev.length ≤ g.hi-g.lo ∧ d.done=old∪d.callsRev.toFinset) := by
  refine ⟨schedule_room,schedule_run g old,physical g old,?_⟩
  intro B t heap;exact ⟨reachable_nodes B g.R g.hi g.original.mem g.root t heap,
    (measured_splice_repair_schedule B g.R g.lo g.hi g.root g.depthLimit g.original.mem old).1 t heap⟩
