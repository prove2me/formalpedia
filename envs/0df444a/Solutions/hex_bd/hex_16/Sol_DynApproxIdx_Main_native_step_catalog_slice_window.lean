-- Prove2me | solution 1 for DynApproxIdx.Main.native_step_catalog_slice_window
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T17:39:58.080119+00:00
-- url     : https://prove2.me/submissions/b1656fb6-5231-4a45-942e-75dde3e45060

import Definitions.hex_42.hex_90.Def_DynApproxIdx_Main_NativeCatalogSliceWindowStep
import Theorems.hex_ee.hex_14.Thm_DynApproxIdx_Main_native_clip_catalog_slice_descriptor

open DynApproxIdx.Main DynApproxIdx.Main.NativeCatalogSliceWindowStep DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.RangeTree.RAM.Expr (reg)
open DynApproxIdx.Main.NativeCatalogSlice
open DynApproxIdx.Main.NativeCatalogSliceWindow (step scratch data configure copy advance)
open DynApproxIdx.Main.NativeFragmentSplit (emin)
open DynApproxIdx.Main.NativeNumericFormation (wordsAt)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

private def val (R : ℕ) (s : NatState) (e : Expr) (x : ℕ) : Prop :=
  e.eval s.mem=x ∧ e.small R s.mem
private theorem regVal {R} (s : NatState) (r v : ℕ) (small : r < 64) (eq : s.mem r=v) (fit : v < R) :
    val R s (reg r) v := ⟨eq,Or.inl small,eq ▸ fit⟩

private theorem putValue {R r e s v} (h : val R s e v) : BEval R (.set r e) s 1 (s.put r v) := by
  rw [←h.1]
  exact .set h.2


private theorem loadedVal {R s e addr word} (loc : val R s e addr) (high : 128 ≤ addr)
    (read : s.mem addr=word) (fit : word < R) : val R s (.load e) word := by
  refine ⟨?_,loc.2,?_,?_⟩
  · change s.mem (e.eval s.mem)=word
    rw [loc.1,read]
  · rw [loc.1]
    exact Or.inr high
  · rw [loc.1,read]
    exact fit

private theorem addVal {R s e f a b} (l : val R s e a) (r : val R s f b) : val R s (e+f) (a+b) := by
  refine ⟨?_,l.2,r.2⟩
  change e.eval s.mem+f.eval s.mem=a+b
  rw [l.1,r.1]

private theorem timesVal {R s e f a b} (l : val R s e a) (r : val R s f b) : val R s (e*f) (a*b) := by
  refine ⟨?_,l.2,r.2⟩
  change e.eval s.mem*f.eval s.mem=a*b
  rw [l.1,r.1]

private theorem subVal {R s e f a b} (l : val R s e a) (r : val R s f b) : val R s (e-f) (a-b) := by
  refine ⟨?_,l.2,r.2⟩
  change e.eval s.mem-f.eval s.mem=a-b
  rw [l.1,r.1]

private theorem minVal {R s e f a b} (l : val R s e a) (r : val R s f b) : val R s (emin e f) (min a b) := by
  refine ⟨?_,l.2,r.2⟩
  change min (e.eval s.mem) (f.eval s.mem)=min a b
  rw [l.1,r.1]

private theorem rowLength {R p : ℕ} (x : Slice) (s : NatState) (pL : 128 ≤ p) (pH : p+6<R)
    (pointer : s.mem 26=p) (row : wordsAt s.mem p (words x)) (fits : x.size<R) :
    val R s (atWord 26 5) x.size := by
  have item : s.mem (p+5)=x.size := by simpa [words] using row 5 (by simp [words])
  exact loadedVal (addVal (regVal s 26 p (by decide) pointer (by omega))
    (show val R s (.lit 5) 5 from ⟨rfl,by change 5<R;omega⟩)) (by omega) item fits

private theorem prepare {R src dst l r i written seen : ℕ} {x : Slice} {back : Bool}
    (s : NatState) (input : Input back R src dst l r i written seen x s) :
    let a:=min x.size (l-seen)
    let b:=min x.size (r-seen)
    ∃ d,BEval R configure s 4 d ∧ d.mem 26=src+6*i ∧ d.mem 27=dst+6*written ∧ d.mem 28=a ∧ d.mem 29=b ∧
      d.input=s.input ∧ d.output=s.output ∧ (∀j,j≠26 → j≠27 → j≠28 → j≠29 → d.mem j=s.mem j) := by
  intro a b
  have high:=input.srcHi
  have room:=input.dstHi
  have ⟨rfit,extent⟩:=input.length
  have lr:=input.order
  obtain ⟨srcReg,lReg,rReg,dstReg,iReg,sReg,wReg⟩:=input.state
  let u:=s.put 26 (src+6*i)
  let v:=u.put 27 (dst+6*written)
  let w:=v.put 28 a
  let d:=w.put 29 b
  have six (s : NatState) : val R s (.lit 6) 6 := ⟨rfl,by change 6<R;omega⟩
  have fU (j : ℕ) (h : j≠26) : u.mem j=s.mem j := Function.update_of_ne h _ _
  have fV (j : ℕ) (a : j≠26) (b : j≠27) : v.mem j=s.mem j :=
    (Function.update_of_ne b _ _).trans (fU j a)
  have fW (j : ℕ) (a : j≠26) (b : j≠27) (c : j≠28) : w.mem j=s.mem j :=
    (Function.update_of_ne c _ _).trans (fV j a b)
  have srcE : val R s (reg 0+6*reg 5) (src+6*i) :=
    addVal (regVal s 0 _ (by decide) srcReg (by omega)) (timesVal (six s) (regVal s 5 _ (by decide) iReg (by omega)))
  have dstE : val R u (reg 4+6*reg 7) (dst+6*written) :=
    addVal (regVal u 4 _ (by decide) dstReg (by omega)) (timesVal (six u) (regVal u 7 _ (by decide) wReg (by omega)))
  have v26 : v.mem 26=src+6*i := by simp [v,u,NatState.put]
  have w26 : w.mem 26=src+6*i := v26
  have vRow : wordsAt v.mem (src+6*i) (words x) := by
    intro j h
    have low:=input.srcLo
    exact (fV _ (by omega) (by omega)).trans (input.row j h)
  have wRow : wordsAt w.mem (src+6*i) (words x) := by
    intro j h
    have low:=input.srcLo
    exact (fW _ (by omega) (by omega) (by omega)).trans (input.row j h)
  have xLo : 128 ≤ src+6*i := by have := input.srcLo;omega
  have vSize:=rowLength x v xLo high v26 vRow (by omega)
  have wSize:=rowLength x w xLo high w26 wRow (by omega)
  have lower : val R v (emin (atWord 26 5) (reg 2-reg 6)) a :=
    minVal vSize (subVal (regVal v 2 l (by decide) lReg (by omega)) (regVal v 6 seen (by decide) sReg (by omega)))
  have upper : val R w (emin (atWord 26 5) (reg 3-reg 6)) b :=
    minVal wSize (subVal (regVal w 3 r (by decide) rReg rfit) (regVal w 6 seen (by decide) sReg (by omega)))
  have first : BEval R (.set 26 (reg 0+6*reg 5)) s 1 u := putValue srcE
  have second : BEval R (.set 27 (reg 4+6*reg 7)) u 1 v := putValue dstE
  have third : BEval R (.set 28 (emin (atWord 26 5) (reg 2-reg 6))) v 1 w := putValue lower
  have fourth : BEval R (.set 29 (emin (atWord 26 5) (reg 3-reg 6))) w 1 d := putValue upper
  exact ⟨d,.seq first (.seq second (.seq third (.seq fourth (.skip _)))),
    by simp [d,w,v,u,NatState.put],by simp [d,w,v,NatState.put],by simp [d,w,NatState.put],
    by simp [d,NatState.put],rfl,rfl,fun j aa bb cc dd=>(Function.update_of_ne dd _ _).trans (fW j aa bb cc)⟩

private theorem advanceRun {R i seen : ℕ} (s : NatState) (x : ℕ)
    (position : s.mem 5=i) (prefixLength : s.mem 6=seen) (fit : seen+x<R) (ifit : i<R) (big : 1<R)
    (rowSize : val R s (atWord 26 5) x) :
    let d:=(s.put 6 (seen+x)).put 5 (i+1)
    BEval R advance s 2 d := by
  intro d
  let v:=s.put 6 (seen+x)
  have summand := regVal (R:=R) s 6 seen (by decide) prefixLength (by omega)
  have first : BEval R (.set 6 (reg 6+atWord 26 5)) s 1 v := putValue (addVal summand rowSize)
  have prev := regVal (R:=R) v 5 i (by decide) position ifit
  have one : val R v 1 1 := ⟨rfl,big⟩
  have next : BEval R (incr 5) v 1 d := putValue (addVal prev one)
  exact .seq first (.seq next (.skip _))

theorem solution : NativeCatalogSliceWindowStep.Spec := by
  constructor
  · intro back R src dst l r i written seen x s input out
    let a:=min x.size (l-seen)
    let b:=min x.size (r-seen)
    let p:=src+6*i
    let q:=dst+6*written
    have lowP : 128 ≤ p := by have := input.srcLo;unfold p;omega
    have lowQ : 128 ≤ q := by have := input.dstLo;unfold q;omega
    have ⟨rfit,extent⟩:=input.length
    have ph : p+6<R := input.srcHi
    have qh : q+6<R := input.dstHi
    have xx : x.size<R := by omega
    have lohi : a≤b := by have := Nat.sub_le_sub_right input.order seen;unfold a b;omega
    obtain ⟨u,prep,up,uq,ua,ub,ui,uo,keep⟩:=prepare s input
    have srcU : wordsAt u.mem p (words x) := by
      intro j hj
      exact (keep (p+j) (by omega) (by omega) (by omega) (by omega)).trans (input.row j hj)
    have iu : u.mem 5=i := (keep 5 (by decide) (by decide) (by decide) (by decide)).trans input.state.2.2.2.2.1
    have su : u.mem 6=seen := (keep 6 (by decide) (by decide) (by decide) (by decide)).trans input.state.2.2.2.2.2.1
    have cu : u.mem 7=written := (keep 7 (by decide) (by decide) (by decide) (by decide)).trans input.state.2.2.2.2.2.2
    have av:=regVal (R:=R) u 28 a (by decide) ua (by have := Nat.min_le_left x.size (l-seen);omega)
    have bv:=regVal (R:=R) u 29 b (by decide) ub (by have := Nat.min_le_left x.size (r-seen);omega)
    have runCopy : ∃ (cost : ℕ) (d : NatState),cost ≤ 8 ∧ BEval R (copy back) u cost d ∧
        wordsAt d.mem q (data out) ∧ d.mem 7=written+out.length ∧ d.input=u.input ∧ d.output=u.output ∧
        ∀j,j≠7 → (j < q ∨ q+6*out.length ≤ j) → d.mem j=u.mem j := by
      by_cases good : a < b
      · have clipped : out=[NativeCatalogSliceClip.clip back x a b] := by simp [out,picked,a,b,good]
        have iv : NativeCatalogSliceClip.Input R p q a b x u :=
          ⟨lowP,ph,lowQ,qh,input.separate,srcU,input.fields,up,uq,ua,ub⟩
        obtain ⟨v,run,stored,_,ip,ot,preserve⟩:=native_clip_catalog_slice_descriptor.2.1
          back R p q a b x u lohi (Nat.min_le_left ..) input.slice input.wordFit iv
        have atV : v.mem 7=written := (preserve 7 (Or.inl (by omega))).trans cu
        let d:=v.put 7 (written+1)
        have change_ : BEval R (incr 7) v 1 d :=
          putValue (addVal (regVal v 7 written (by decide) atV (by unfold q at qh;omega))
            (show val R v (.lit 1) 1 from ⟨rfl,by change 1<R;omega⟩))
        refine ⟨8,d,le_rfl,.yes ⟨av.2,bv.2⟩ (by rw [av.1,bv.1];exact good) (.seq run change_),?_,?_,ip,ot,?_⟩
        · rw [clipped]
          intro j hx
          exact (Function.update_of_ne (by omega : q+j≠7) _ _).trans (stored j (by simpa [data] using hx))
        · simp [d,NatState.put,clipped]
        · intro j ne range
          exact (Function.update_of_ne ne _ _).trans (preserve j (by simpa [clipped] using range))
      · have empty : out=[] := by simp [out,picked,a,b,good]
        exact ⟨1,u,by decide,.no ⟨av.2,bv.2⟩ (by rw [av.1,bv.1];omega) (.skip _),
          by simp [empty,data,wordsAt],by simpa [empty] using cu,rfl,rfl,fun _ _ _=>rfl⟩
    obtain ⟨iCopy,v,cb,copied,array,cv,vi,vo,frame⟩:=runCopy
    have len : out.length≤1 := by unfold out picked;dsimp only;split <;>simp
    have pv : v.mem 26=p := (frame 26 (by decide) (Or.inl (by omega))).trans up
    have sv : v.mem 6=seen := (frame 6 (by decide) (Or.inl (by omega))).trans su
    have iv : v.mem 5=i := (frame 5 (by decide) (Or.inl (by omega))).trans iu
    have physicalRow : wordsAt v.mem p (words x) := by
      intro j jj
      have valid : j<6 := by simpa [words] using jj
      have sep := input.separate
      have away : p+j < q ∨ q+6*out.length ≤ p+j := by change p+6 ≤ q ∨ q+6 ≤ p at sep;omega
      exact (frame _ (by omega) away).trans (srcU _ jj)
    have atSize := rowLength x v lowP ph pv physicalRow xx
    let d:=(v.put 6 (seen+x.size)).put 5 (i+1)
    have complete := advanceRun v x.size iv sv extent (by unfold p at ph;omega) (by omega) atSize
    have final (j : ℕ) (na : j≠5) (nb : j≠6) : d.mem j=v.mem j :=
      (Function.update_of_ne na _ _).trans (Function.update_of_ne nb _ _)
    refine ⟨4+(iCopy+2),d,by omega,.seq prep (.seq copied complete),?_,?_,?_,?_,vi.trans ui,vo.trans uo,?_⟩
    · intro j hj
      exact (final _ (by omega) (by omega)).trans (array j hj)
    · simp [d,NatState.put]
    · simp [d,NatState.put]
    · exact (final 7 (by decide) (by decide)).trans cv
    · intro j no rg
      have ex (p : ℕ) (h : p∈NativeCatalogSliceWindow.scratch) : j≠p := fun eq=>no (eq ▸ h)
      exact (final j (ex _ (by decide)) (ex _ (by decide))).trans
        ((frame j (ex _ (by decide)) rg).trans (keep j (ex _ (by decide)) (ex _ (by decide)) (ex _ (by decide)) (ex _ (by decide))))
  · intro back
    have one : configure.room := by
      dsimp [configure,cmds,atWord,emin,Cmd.room,Expr.need]
      decide
    have last : advance.room := by
      dsimp [advance,cmds,atWord,incr,Cmd.room,Expr.need]
      decide
    have branch : (copy back).room :=
      ⟨⟨by decide,by decide⟩,⟨native_clip_catalog_slice_descriptor.2.2 back,by dsimp [incr,Cmd.room,Expr.need];decide⟩,True.intro⟩
    exact ⟨one,branch,last⟩
