-- Prove2me | solution 1 for DynApproxIdx.Main.native_dual_patch_fringe_stable
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-11T21:07:05.22318+00:00
-- url     : https://prove2.me/submissions/d1e7430f-08ad-491e-a1dc-766d41228f16

import Definitions.hex_30.hex_77.Def_DynApproxIdx_Main_NativeDualPatchFringeStable
import Theorems.hex_6a.hex_28.Thm_DynApproxIdx_Main_native_tree_nodes_placed
import Theorems.hex_63.hex_b4.Thm_DynApproxIdx_Main_native_transport_query_measured_health
import Theorems.hex_bb.hex_70.Thm_DynApproxIdx_Main_native_transport_signature_reachable_records
import Theorems.hex_6d.hex_e0.Thm_DynApproxIdx_Main_native_lookup_ready_frame

open DynApproxIdx.Main
open DynBrooks TemporarySideJournal FixedScaleController DirectoryParseRepair DualPatchFringes
open NativeExecuteEditLayer NativeDualPatchFringeStable NativeSignatureReachabilityTransport
open NativeNumericFormation NativeMeasuredSplice SignatureArena SignatureProvenance MeasuredSpliceCompanion

theorem solution : NativeDualPatchFringeStable.Spec := by
  intro w p c d htable hhigh hin hmem
  let a := p.current.arena
  let D := p.current.table
  let j := p.current.pass
  let H := p.current.layers
  let top := p.current.top
  let U := p.current.U
  let x := p.current.original
  let done := p.current.old
  let s := TemporarySideJournal.observe c
  let t := TemporarySideJournal.observe d
  let lower := DirectoryParseRepair.minSource D H
  have lowerBound : 192 ≤ lower := by
    simp [lower, DirectoryParseRepair.minSource, D, H]
    omega
  have same (i : ℕ) (hi : 128 ≤ i) : t.mem i = s.mem i := by
    change (d.mem i).toNat = (c.mem i).toNat
    exact congrArg BitVec.toNat (hmem i hi)
  have control : windowData U p.current.row D j H p.current.cut p.before.length p.after.length
      p.oldMiddle p.newMiddle t.mem := by
    rcases hin.control with ⟨hD, hH, hU, hj, hi, hremove, hcount, hold, hnew, hrow⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · calc
        t.mem (FixedScaleController.header+4) = s.mem (FixedScaleController.header+4) :=
          same _ (by simp [FixedScaleController.header])
        _ = D := hD
    · calc
        t.mem (FixedScaleController.header+5) = s.mem (FixedScaleController.header+5) :=
          same _ (by simp [FixedScaleController.header])
        _ = H := hH
    · calc
        t.mem (FixedScaleController.header+7) = s.mem (FixedScaleController.header+7) :=
          same _ (by simp [FixedScaleController.header])
        _ = U := hU
    · calc t.mem passCell = s.mem passCell := same _ (by norm_num [passCell])
        _ = j := hj
    · calc t.mem cutCell = s.mem cutCell := same _ (by norm_num [cutCell])
        _ = p.current.cut := hi
    · calc t.mem removeCell = s.mem removeCell := same _ (by norm_num [removeCell])
        _ = p.before.length := hremove
    · calc t.mem lengthCell = s.mem lengthCell := same _ (by norm_num [lengthCell])
        _ = p.after.length := hcount
    · calc t.mem oldMiddle = s.mem oldMiddle := same _ (by norm_num [oldMiddle])
        _ = p.oldMiddle := hold
    · calc t.mem newMiddle = s.mem newMiddle := same _ (by norm_num [newMiddle])
        _ = p.newMiddle := hnew
    · intro i
      calc
        t.mem (FixedScaleController.rowAddress D j + i.val) =
            s.mem (FixedScaleController.rowAddress D j + i.val) :=
          same _ (by have := htable; simp [FixedScaleController.rowAddress]; omega)
        _ = p.current.row.words[i.val]! := hrow i
  rcases hin.arena with ⟨hB, hlimit, limitC, _, _, _⟩
  have sourceCapacity : top ≤ a.limit := hin.sourceCapacity
  have lowerC : lower ≤ a.C := hin.sourceFloor.trans (sourceCapacity.trans limitC)
  have plane20 : ∀q,q<a.limit → ∀k,k<20 → t.mem (base a.C q+k)=s.mem (base a.C q+k) := by
    intro q hq k hk
    apply same _ (by simp [base]; omega)
  have treeFrame : Healthy (NativeParseInfo.kind p.op) a top t.mem done := by
    exact native_transport_query_measured_health (NativeParseInfo.kind p.op) a lower top top done
      s t hin.tree le_rfl (by omega) hhigh (by
        intro i hlo hit
        exact same i (by omega)) plane20
  have rootAddrEq : t.mem (FixedScaleController.rowAddress D j) = s.mem (FixedScaleController.rowAddress D j) := by
    exact same _ (by simp [FixedScaleController.rowAddress]; omega)
  have nodeFloor : ∀q,q∈SignatureProvenance.optional s (FixedScaleController.rowAddress D j) x → lower ≤ q := by
    intro q hq
    have hqdone := native_tree_nodes_placed (NativeParseInfo.kind p.op) a top done s
      (FixedScaleController.rowAddress D j) x hin.tree hin.ready hin.dictionary q hq
    exact hhigh q hqdone
  have frames : NativeSignatureReachabilityTransport.Frames s.mem t.mem
      (SignatureProvenance.optional s (FixedScaleController.rowAddress D j) x) := by
    intro q hq k hk
    have hqfloor := nodeFloor q hq
    exact same (q+k) (by omega)
  have dictionary : SignatureArena.optionPlaced a.B a.R top t
      (FixedScaleController.rowAddress D j) x := by
    exact (native_transport_signature_reachable_records.2.2 a.B a.R top a.B top
      (FixedScaleController.rowAddress D j) (FixedScaleController.rowAddress D j) s t x
      hin.dictionary le_rfl le_rfl rootAddrEq frames).1
  have ready : NativeMeasuredSplice.rootReady t.mem done
      (FixedScaleController.rowAddress D j) x := by
    change NativeMeasuredSplice.rootReady t.mem done
      (FixedScaleController.rowAddress D j) p.current.original
    cases hx : p.current.original with
    | none => simp [NativeMeasuredSplice.rootReady, hx]
    | some tree =>
      have hready := hin.ready
      simp [NativeMeasuredSplice.rootReady, hx] at hready ⊢
      rw [rootAddrEq]
      exact hready
  have plane32 : ∀q,q∈done → ∀k,k<32 →
      t.mem (MeasuredSpliceCompanion.base a.C q+k)=s.mem (MeasuredSpliceCompanion.base a.C q+k) := by
    intro q hq k hk
    exact same _ (by simp [MeasuredSpliceCompanion.base]; omega)
  have measured : NativeMeasuredSplice.lookupReady (NativeParseInfo.kind p.op) a t.mem
      (FixedScaleController.rowAddress D j) x := by
    exact native_lookup_ready_frame (NativeParseInfo.kind p.op) a top s.mem t.mem done
      (FixedScaleController.rowAddress D j) x hin.tree hin.ready hin.measured rootAddrEq plane32
  rcases hin.controls with ⟨leftEdge, rightEdge, hscratch⟩
  have oldWords : wordsAt t.mem p.oldMiddle (source p.current.widths p.current.sides p.before) := by
    intro i hi
    calc
      t.mem (p.oldMiddle+i) = s.mem (p.oldMiddle+i) :=
        same _ (by have hband := hin.oldWindow.1; omega)
      _ = (source p.current.widths p.current.sides p.before)[i]! := hin.oldWords i hi
  have newWords : wordsAt t.mem p.newMiddle (source p.current.widths p.current.sides p.after) := by
    intro i hi
    calc
      t.mem (p.newMiddle+i) = s.mem (p.newMiddle+i) :=
        same _ (by have hband := hin.newWindow.1; omega)
      _ = (source p.current.widths p.current.sides p.after)[i]! := hin.newWords i hi
  have Ufloor : 128 ≤ U := by
    have hlim : 128 ≤ p.current.arena.limit := hlimit
    rw [hin.heapLimit] at hlim
    exact hlim
  have oldSideFloor : 128 ≤ sideBase U H p.current.row := by
    have hbase : 128 ≤ DualPatchFringes.scratch U+67 := by
      simp [DualPatchFringes.scratch]
      omega
    by_cases hside : p.current.row.side=0
    · simp only [sideBase, if_pos hside]
      have hbottom : DualPatchFringes.scratch U+67 ≤ zeroPlane U H := by
        simpa [sideBase, zeroPlane, hside] using hin.bottomBits
      exact hbase.trans hbottom
    · simp only [sideBase, if_neg hside]
      have hbottom : DualPatchFringes.scratch U+67 ≤ p.current.row.side := by
        simpa [sideBase, hside] using hin.bottomBits
      exact hbase.trans hbottom
  have widthFloor : 128 ≤ widths U := by
    simp [DualPatchFringes.widths]
    omega
  have leftStable : edgeCells a.R (widths U) (sideBase U H p.current.row)
      p.oldMiddle p.before.length p.current.widths p.current.sides t
      (NativeEditFringes.left p.op p.name
        ((NativeEditFringes.sequence p.decode (form x)).take p.current.cut))
      (NativeEditFringes.right p.op p.name
        ((NativeEditFringes.sequence p.decode (form x)).drop (p.current.cut+p.before.length))) := by
    intro id hid
    rcases leftEdge id hid with ⟨hr, hw, hwb, hsb, hna, hnb, hv, hs⟩
    refine ⟨hr, hw, hwb, hsb, hna, hnb, ?_, ?_⟩
    · calc
        t.mem (widths U+id) = s.mem (widths U+id) := same _ (by
          have h := widthFloor
          omega)
        _ = p.current.widths id := hv
    · calc
        t.mem (sideBase U H p.current.row+id) = s.mem (sideBase U H p.current.row+id) :=
          same _ (by
            have h := oldSideFloor
            omega)
        _ = if p.current.sides id then 1 else 0 := hs
  have rightStable : edgeCells a.R (widths U) (sideBase U H p.current.row)
      p.newMiddle p.after.length p.current.widths p.current.sides t
      (NativeEditFringes.left p.op p.name
        ((NativeEditFringes.sequence p.decode (form x)).take p.current.cut))
      (NativeEditFringes.right p.op p.name
        ((NativeEditFringes.sequence p.decode (form x)).drop (p.current.cut+p.before.length))) := by
    intro id hid
    rcases rightEdge id hid with ⟨hr, hw, hwb, hsb, hna, hnb, hv, hs⟩
    refine ⟨hr, hw, hwb, hsb, hna, hnb, ?_, ?_⟩
    · calc
        t.mem (widths U+id) = s.mem (widths U+id) := same _ (by
          have h := widthFloor
          omega)
        _ = p.current.widths id := hv
    · calc
        t.mem (sideBase U H p.current.row+id) = s.mem (sideBase U H p.current.row+id) :=
          same _ (by
            have h := oldSideFloor
            omega)
        _ = if p.current.sides id then 1 else 0 := hs
  refine ⟨control, hin.arena, hin.ordinal, hin.directory, hin.sourceFloor, hin.sourceCapacity,
    hin.heapLimit, hin.height, hin.plane, hin.levelFit, hin.oldFit, hin.newFit, hin.extent,
    hin.planeGap, hin.upperBits, hin.bottomBits, dictionary, treeFrame, ready, measured,
    hin.faithful, hin.oldWindow, hin.newWindow, hin.oldBeyond, hin.newBeyond, hin.disjoint,
    oldWords, newWords, ?_⟩
  exact ⟨leftStable, rightStable, hscratch⟩

