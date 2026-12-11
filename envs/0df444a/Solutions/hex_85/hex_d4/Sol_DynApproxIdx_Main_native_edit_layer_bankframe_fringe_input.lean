-- Prove2me | solution 1 for DynApproxIdx.Main.native_edit_layer_bankframe_fringe_input
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-11T19:32:18.696161+00:00
-- url     : https://prove2.me/submissions/a8324eae-dc9f-4ef4-ba7c-1423a93dd5f0

import Definitions.hex_8f.hex_fb.Def_DynApproxIdx_Main_NativeEditLayerBankFrameFringeInput
import Theorems.hex_6a.hex_28.Thm_DynApproxIdx_Main_native_tree_nodes_placed
import Theorems.hex_63.hex_b4.Thm_DynApproxIdx_Main_native_transport_query_measured_health
import Theorems.hex_bb.hex_70.Thm_DynApproxIdx_Main_native_transport_signature_reachable_records
import Theorems.hex_6d.hex_e0.Thm_DynApproxIdx_Main_native_lookup_ready_frame
import Theorems.hex_61.hex_3a.Thm_DynApproxIdx_Main_native_edit_layer_bankframe_windows

namespace DynApproxIdx.Main
open DynBrooks TemporarySideJournal FixedScaleController DirectoryParseRepair DualPatchFringes
open NativeExecuteEditLayer NativePatchWindowLoad NativeEditLayerBankFrameFringeInput
open NativeSignatureReachabilityTransport NativeNumericFormation NativeMeasuredSplice
open SignatureArena SignatureProvenance MeasuredSpliceCompanion

theorem solution_impl : NativeEditLayerBankFrameFringeInput.Spec := by
  intro w p c u htable hhigh hin hframe
  let a := p.current.arena
  let D := p.current.table
  let j := p.current.pass
  let H := p.current.layers
  let top := p.current.top
  let U := p.current.U
  let x := p.current.original
  let done := p.current.old
  let s := TemporarySideJournal.observe c
  let d := TemporarySideJournal.observe u
  let lower := DirectoryParseRepair.minSource D H
  have frame := hframe
  rcases hframe with ⟨_, _, _, hmem⟩
  have lowerBound : 192 ≤ lower := by
    simp [lower, DirectoryParseRepair.minSource]
    omega
  have topLow : lower ≤ top := hin.sourceFloor
  have topLimit : top ≤ a.limit := hin.sourceCapacity
  have heap : a.limit = U := hin.heapLimit
  rcases hin.arena with ⟨_, _, limitC, _, _, _⟩
  have lowerC : lower ≤ a.C := by
    exact topLow.trans (topLimit.trans limitC)
  have same (i : ℕ) (hi : 128 ≤ i)
      (ho : i ≠ limitField .old) (hn : i ≠ limitField .new) : d.mem i = s.mem i := by
    change (u.mem i).toNat = (c.mem i).toNat
    exact congrArg BitVec.toNat (hmem i (Or.inr hi)
      (by simpa [limitField] using ho) (by simpa [limitField] using hn))
  have controls := native_edit_layer_bankframe_windows p c u htable hin frame
  have plane20 : ∀q,q<a.limit → ∀k,k<20 → d.mem (base a.C q+k)=s.mem (base a.C q+k) := by
    intro q hq k hk
    have hc : 192 ≤ a.C := by omega
    apply same (base a.C q+k) (by simp [base]; omega)
      (by simp [base, limitField]; omega) (by simp [base, limitField]; omega)
  have treeFrame : Healthy (NativeParseInfo.kind p.op) a top d.mem done := by
    exact native_transport_query_measured_health (NativeParseInfo.kind p.op) a lower top top done
      s d hin.tree le_rfl (by omega) hhigh (by
        intro i hlo hit
        exact same i (by omega) (by simp [limitField]; omega) (by simp [limitField]; omega)) plane20
  have rootEq : d.mem (FixedScaleController.rowAddress D j) = s.mem (FixedScaleController.rowAddress D j) := by
    apply same (FixedScaleController.rowAddress D j) (by
      simp [FixedScaleController.rowAddress]
      omega) <;> simp [FixedScaleController.rowAddress, limitField] <;> omega
  have nodeFloor : ∀q,q∈SignatureProvenance.optional s (FixedScaleController.rowAddress D j) x → lower ≤ q := by
    intro q hq
    have hqdone := native_tree_nodes_placed (NativeParseInfo.kind p.op) a top done s
      (FixedScaleController.rowAddress D j) x hin.tree hin.ready hin.dictionary q hq
    exact hhigh q hqdone
  have frames : NativeSignatureReachabilityTransport.Frames s.mem d.mem
      (SignatureProvenance.optional s (FixedScaleController.rowAddress D j) x) := by
    intro q hq k hk
    have hqfloor := nodeFloor q hq
    apply same (q+k) (by omega) (by simp [limitField]; omega) (by simp [limitField]; omega)
  have dictionary : SignatureArena.optionPlaced a.B a.R top d
      (FixedScaleController.rowAddress D j) x := by
    exact (native_transport_signature_reachable_records.2.2 a.B a.R top a.B top
      (FixedScaleController.rowAddress D j) (FixedScaleController.rowAddress D j) s d x
      hin.dictionary le_rfl le_rfl rootEq frames).1
  have ready : NativeMeasuredSplice.rootReady d.mem done
      (FixedScaleController.rowAddress D j) x := by
    change NativeMeasuredSplice.rootReady d.mem done
      (FixedScaleController.rowAddress D j) p.current.original
    have hready := hin.ready
    cases hx : p.current.original with
    | none => simp [NativeMeasuredSplice.rootReady, hx]
    | some t =>
      simp [NativeMeasuredSplice.rootReady, hx] at hready ⊢
      rw [rootEq]
      exact hready
  have plane32 : ∀q,q∈done → ∀k,k<32 →
      d.mem (MeasuredSpliceCompanion.base a.C q+k)=s.mem (MeasuredSpliceCompanion.base a.C q+k) := by
    intro q hq k hk
    have hc : 192 ≤ a.C := by omega
    apply same (MeasuredSpliceCompanion.base a.C q+k) (by
      simp [MeasuredSpliceCompanion.base]
      omega) (by simp [MeasuredSpliceCompanion.base, limitField]; omega)
      (by simp [MeasuredSpliceCompanion.base, limitField]; omega)
  have measured : NativeMeasuredSplice.lookupReady (NativeParseInfo.kind p.op) a d.mem
      (FixedScaleController.rowAddress D j) x := by
    exact native_lookup_ready_frame (NativeParseInfo.kind p.op) a top s.mem d.mem done
      (FixedScaleController.rowAddress D j) x hin.tree hin.ready hin.measured rootEq plane32
  rcases controls with ⟨control, oldWords, newWords, edgeControls⟩
  rcases hin.controls with ⟨_, _, hwidths⟩
  refine ⟨control, hin.arena, hin.ordinal, hin.directory, hin.sourceFloor, hin.sourceCapacity,
    hin.heapLimit, hin.height, hin.plane, hin.levelFit, hin.oldFit, hin.newFit, hin.extent,
    hin.planeGap, hin.upperBits, hin.bottomBits, dictionary, treeFrame, ready, measured,
    hin.faithful, hin.oldWindow, hin.newWindow, hin.oldBeyond, hin.newBeyond, hin.disjoint,
    oldWords, newWords, ?_⟩
  exact edgeControls
end DynApproxIdx.Main

theorem solution : DynApproxIdx.Main.NativeEditLayerBankFrameFringeInput.Spec := DynApproxIdx.Main.solution_impl
