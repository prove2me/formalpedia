-- Prove2me | solution 1 for DynApproxIdx.Main.native_sample_serialized_parent_window
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T18:30:18.902364+00:00
-- url     : https://prove2.me/submissions/02115905-dcb7-438e-af4f-b5f578cf7aba

import Definitions.hex_d6.hex_70.Def_DynApproxIdx_Main_NativePermanentPatchSides
import Theorems.hex_2d.hex_0d.Thm_DynApproxIdx_Main_native_load_permanent_partition_window
import Theorems.hex_60.hex_dc.Thm_DynApproxIdx_Main_native_sample_permanent_parent_partition
import Theorems.hex_22.hex_ef.Thm_DynApproxIdx_Main_native_command_link
open DynBrooks DynApproxIdx.Main RangeTree.RAM TemporarySideJournal NativeLazyParseSide NativeAllQuerySides NativeReadSideBatch
open NativePermanentSideArguments NativePatchWindowLoad NativePermanentPatchSides NativeSubstringPassInput
set_option maxHeartbeats 4200000
set_option maxRecDepth 15000
private theorem blen (code : Block) (pc : ℕ) : (code.code pc).length=code.size := by
  induction code generalizing pc <;> simp [Block.code, Block.size, *] <;> omega
private theorem leftAt {P A B : Program} {e : ℕ} (h : At P e (A++B)) : At P e A := by
  intro j hj;exact (h j (by simp;omega)).trans (List.getElem?_append_left hj)
private theorem afterAt {P A B : Program} {e : ℕ} (h : At P e (A++B)) : At P (e+A.length) B := by
  intro j hj;have where_:=h (A.length+j) (by simp;omega)
  rw [List.getElem?_append_right (by omega),Nat.add_sub_cancel_left] at where_
  simpa only [Nat.add_assoc] using where_
private theorem splitTime {w : ℕ} (P : Program) (ω : ℕ→BitVec w) (c : Config w) (n m : ℕ) :
    run P ω c (n+m)=run P ω (run P ω c n) m := by
  rw [Nat.add_comm n m,run,Function.iterate_add_apply];rfl
private theorem copyCell {w : ℕ} {a f : ℕ} {m n : ℕ→BitVec w} (v : Option Bool)
    (side : n a=m a) (flag : n f=m f) (h : cell m a f v) : cell n a f v := by
  cases v <;>simpa [cell,side,flag] using h
private def Progress {w : ℕ} (P : Program) (ω : ℕ→BitVec w) (s : Config w) (n slack : ℕ) :=
  (∀j<n,¬IsCompleted P (run P ω s j)) ∧ ∀j ≤ n,usedCells (run P ω s j) ≤ usedCells s+↑n+↑slack

private theorem join {w : ℕ} (P : Program) (ω : ℕ→BitVec w) (s : Config w) (n m x y : ℕ)
    (a : Progress P ω s n x) (b : Progress P ω (run P ω s n) m y) :
    Progress P ω s (n+m) (x+y) := by
  refine ⟨?_,?_⟩
  · intro j hj
    by_cases small:j<n
    · exact a.1 _ small
    rw [show j=n+(j-n) by omega,splitTime]
    exact b.1 _ (by omega)
  · intro j hj
    by_cases small:j ≤ n
    · have h1 : (↑n:ℕ∞) ≤ ↑(n+m) := by exact_mod_cast (show n ≤ n+m by omega)
      have h2 : (↑x:ℕ∞) ≤ ↑(x+y) := by exact_mod_cast (show x ≤ x+y by omega)
      exact (a.2 _ small).trans (add_le_add (add_le_add le_rfl h1) h2)
    rw [show j=n+(j-n) by omega,splitTime]
    calc
      _ ≤ usedCells (run P ω s n)+↑m+↑y := b.2 _ (by omega)
      _ ≤ usedCells s+↑n+↑x+↑m+↑y := add_le_add (add_le_add (a.2 _ le_rfl) le_rfl) le_rfl
      _ = _ := by push_cast;abel

private theorem observed {w : ℕ} (s : Config w) : Matches (observe s) (view s) := by
  refine ⟨?_,rfl,rfl⟩
  intro i hi;rfl

private theorem sameHandles (ids : List ℕ) {m n : ℕ→ℕ} {p : ℕ} (lo:128 ≤ p) (h:Handles m p ids)
    (frame:∀i,128 ≤ i → n i=m i) : Handles n p ids := by
  induction ids generalizing p with
  | nil=>trivial
  | cons x xs ih=>exact ⟨(frame _ (by omega)).trans h.1,ih (by omega) h.2⟩

theorem solution : NativePermanentPatchSides.Spec := by
  intro σ w N base U src pc which ids W cache P ω c ready here entry plane trace
  let s:=observe c
  let p:=W.planes
  let lim:=W.packets+3*ids.length
  obtain ⟨h0,baseLo,loc,atBase,atU,rBase,count,block,well,idFit,hands,nonzero,width0,width1,width2,width3,width4,baseFit,layout,
    journalLo,journalFit,workLo,between,above,sgn,srcLo,packLo,sc,dc,separate,empty,known⟩:=ready
  obtain ⟨z,tr,args,zi,zo,frame⟩:=native_load_permanent_partition_window.1 (cap σ) base U src ids.length which W s h0 baseLo loc sc atBase atU rBase count block well
  obtain ⟨n,nt,point,link,inside,peak⟩:=native_command_link _ (native_load_permanent_partition_window.2 which) σ w width0 s z 10 tr P ω pc c entry (leftAt here) (observed c)
  let u:=run P ω c n
  have high (i:ℕ) (low:128 ≤ i) : u.mem i=c.mem i := BitVec.eq_of_toNat_eq
    ((link.mem i (.inr low)).trans (frame i (by simp [NativePermanentSideArguments.changed];omega)))
  have handles : Handles (observe u).mem src ids := sameHandles ids srcLo hands (fun i hi=>congrArg BitVec.toNat (high i hi))
  have preserveCache (a b : ℕ) (lo:128 ≤ a) (hi:128 ≤ b) (data : Cache) (old:cached c.mem a b N data) : cached u.mem a b N data :=
    fun i valid=>copyCell (data i) (high _ (by omega)) (high _ (by omega)) (old i valid)
  change Layout (cap σ) N base p at layout
  have loP : 128 ≤ p.persistentSide := layout.floor
  have loF : 128 ≤ p.persistentFlag := by have a:=layout.pside;omega
  have loQ : 128 ≤ p.querySide := by have a:=layout.pflag;omega
  have loR : 128 ≤ p.queryFlag := by have a:=layout.qside;omega
  have reg (i : ℕ) (small:i<64) : (observe u).mem i=z.mem i := link.mem i (.inl small)
  obtain ⟨r40,r41,r42,r43,r35,r57,r59,r60,r30,r29⟩:=args
  have arg : NativePermanentSidePackets.Arg σ N base src W.packets W.work W.journal ids p cache u :=
    ⟨nonzero,width1,width2,width3,width4,baseFit,layout,idFit,journalLo,journalFit,workLo,between,above,sgn,srcLo,packLo,sc,dc,separate,
      (reg 30 (by decide)).trans r30,(reg 29 (by decide)).trans r29,(reg 35 (by decide)).trans r35,handles,
      (reg 40 (by decide)).trans r40,(reg 41 (by decide)).trans r41,(reg 42 (by decide)).trans r42,(reg 43 (by decide)).trans r43,
      (reg 57 (by decide)).trans r57,(reg 59 (by decide)).trans r59,(reg 60 (by decide)).trans r60,
      preserveCache _ _ loP loF _ empty,preserveCache _ _ loQ loR _ known⟩
  have atScan:=afterAt (A:=(NativePermanentSideArguments.program which).emit.code pc) (B:=NativePermanentSidePackets.code (scanAt pc which)) here
  rw [blen] at atScan
  obtain ⟨m,mt,finish,coins,updated,emp,chosen,new60,log,di,doo,frame',alive,space⟩:=native_sample_permanent_parent_partition σ w N base src W.packets W.work W.journal (scanAt pc which)
    ids p cache P ω u arg atScan point
  have sameCoin : u.coinPos=c.coinPos := (peak n le_rfl).1
  rw [sameCoin] at coins updated chosen new60 log frame'
  have p1 : Progress P ω c n 0 := ⟨fun i hi=>(inside i hi).2.2,fun i hi=>by
    simpa using (peak i hi).2.trans (add_le_add le_rfl (by exact_mod_cast hi))⟩
  have p2 : Progress P ω u m (7*ids.length) := ⟨alive,space⟩
  have prog:=join P ω c n m 0 (7*ids.length) p1 p2
  refine ⟨n+m,by unfold budget;omega,?_⟩
  dsimp only
  rw [splitTime P ω c n m]
  refine ⟨finish,coins,updated,emp,chosen,new60,log,di.trans (link.input.trans zi),doo.trans (link.output.trans zo),?_,prog.1,by simpa using prog.2⟩
  intro j hj a b c e
  exact (frame' j hj a b c e).trans (high j hj)
