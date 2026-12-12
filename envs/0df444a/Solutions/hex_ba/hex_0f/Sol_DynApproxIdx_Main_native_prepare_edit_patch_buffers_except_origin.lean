-- Prove2me | solution 1 for DynApproxIdx.Main.native_prepare_edit_patch_buffers_except_origin
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-12T05:42:22.98625+00:00
-- url     : https://prove2.me/submissions/de9311ff-1ee1-47c5-9665-a9e2d1875359

import Definitions.hex_07.hex_5b.Def_DynApproxIdx_Main_NativePrepareEditPatchBuffersExceptOrigin
import Theorems.hex_c4.hex_62.Thm_DynApproxIdx_Main_native_fixed_scale_dual_fringe_buffers
import Theorems.hex_76.hex_fd.Thm_DynApproxIdx_Main_native_load_serialized_patch_window

open DynApproxIdx.Main NativePrepareEditPatchBuffersExceptOrigin
open DynBrooks RangeTree.RAM FixedScaleController DualPatchFringes NativeEditFringes NativePatchWindowLoad
open NativeMeasuredSplice OrderedNameTable NativeRunBoundaries NativeNumericFormation

theorem solution : NativePrepareEditPatchBuffersExceptOrigin.Spec := by
  intro op a D j H top U row x done dec name i bo bn before after w side s hin horigin
  let C := NativePrepareEditPatchBuffers.program op
  have dual := native_fixed_scale_dual_fringe_buffers op a D j H top U row x done dec name i bo bn before after w side
  obtain ⟨roomDual, runDual, _⟩ := dual
  obtain ⟨kd, d, hcost, ed, out⟩ := runDual s hin
  have loadSpec := native_load_serialized_patch_window
  have hlimit : a.limit = U := hin.heapLimit
  have hlim : 128 ≤ a.limit := hin.arena.2.1
  have hU128 : 128 ≤ U := by omega
  have h155 : NativePatchWindowLoad.savedOrigin < a.R := by
    have h := hin.oldBeyond
    have hband := hin.oldWindow.1
    have hRband := hin.oldWindow.2
    simp [DualPatchFringes.scratch] at h
    rw [show NativePatchWindowLoad.savedOrigin = 155 from rfl]
    omega
  have hrec : Record op name ((sequence dec (form x)).take i)
      ((sequence dec (form x)).drop (i+before.length)) d := by
    simpa [DualPatchFringes.Output] using out.2.2.1
  have h50 : d.mem 50 = NativeEditFringes.origin op
      ((sequence dec (form x)).take i) := by
    simpa [NativeEditFringes.Record] using hrec.2.2.2.2
  have h50origin : d.mem 50 = NativePrepareEditPatchBuffers.origin op x dec i := by
    simpa [NativePrepareEditPatchBuffers.origin] using h50
  have h50fit : d.mem 50 < a.R := by rw [h50origin]; exact horigin
  have keepEval := loadSpec.2.2.1 a.R d h155 h50fit
  let d' := d.put NativePatchWindowLoad.savedOrigin (d.mem 50)
  have keepRun : BEval a.R NativePatchWindowLoad.keepOrigin d 1 d' := by
    simpa [d', NativePatchWindowLoad.keepOrigin] using keepEval
  have evalC : BEval a.R C s (kd+1) d' := by
    have hseq : BEval a.R
        (Cmd.seq (DualPatchFringes.program (NativeParseInfo.kind op)) NativePatchWindowLoad.keepOrigin)
        s (kd+1) d' := .seq ed keepRun
    simpa [C, NativePrepareEditPatchBuffers.program] using hseq
  have memKeep (z : ℕ) (hne : z ≠ NativePatchWindowLoad.savedOrigin) : d'.mem z = d.mem z := by
    simp [d', NatState.put, Function.update_of_ne hne]
  have rec' : Record op name ((sequence dec (form x)).take i)
      ((sequence dec (form x)).drop (i+before.length)) d' := by
    unfold NativeEditFringes.Record at hrec ⊢
    rcases hrec with ⟨h48, h49, h62, h63, h50⟩
    exact ⟨by rw [memKeep 48 (by decide)]; exact h48,
      by rw [memKeep 49 (by decide)]; exact h49,
      by rw [memKeep 62 (by decide)]; exact h62,
      by rw [memKeep 63 (by decide)]; exact h63,
      by rw [memKeep 50 (by decide)]; exact h50⟩
  have oldSpan' : span d'.mem oldSpan bo w side
      (NativeEditFringes.left op name ((sequence dec (form x)).take i))
      (NativeEditFringes.right op name ((sequence dec (form x)).drop (i+before.length))) before := by
    rcases out.2.2.2.1 with ⟨h0, h1, hw⟩
    refine ⟨?_, ?_, ?_⟩
    · change d'.mem oldSpan = _
      rw [memKeep oldSpan (by decide), h0]
    · change d'.mem (oldSpan+1) = _
      rw [memKeep (oldSpan+1) (by decide), h1]
    · intro idx hi
      have hlen : (NativeEditFringes.left op name ((sequence dec (form x)).take i)).toList.length ≤ 1 := by
        cases NativeEditFringes.left op name ((sequence dec (form x)).take i) <;> simp
      have hfloor : bo-3 ≤ bo-3*(NativeEditFringes.left op name ((sequence dec (form x)).take i)).toList.length := by omega
      have haddr : NativePatchWindowLoad.savedOrigin <
          bo-3*(NativeEditFringes.left op name ((sequence dec (form x)).take i)).toList.length+idx := by
        have hb := hin.oldBeyond
        simp [DualPatchFringes.scratch] at hb
        rw [show NativePatchWindowLoad.savedOrigin = 155 from rfl]
        omega
      rw [memKeep _ (by omega)]
      exact hw idx hi
  have newSpan' : span d'.mem newSpan bn w side
      (NativeEditFringes.left op name ((sequence dec (form x)).take i))
      (NativeEditFringes.right op name ((sequence dec (form x)).drop (i+before.length))) after := by
    rcases out.2.2.2.2.1 with ⟨h0, h1, hw⟩
    refine ⟨?_, ?_, ?_⟩
    · change d'.mem newSpan = _
      rw [memKeep newSpan (by decide), h0]
    · change d'.mem (newSpan+1) = _
      rw [memKeep (newSpan+1) (by decide), h1]
    · intro idx hi
      have hlen : (NativeEditFringes.left op name ((sequence dec (form x)).take i)).toList.length ≤ 1 := by
        cases NativeEditFringes.left op name ((sequence dec (form x)).take i) <;> simp
      have haddr : NativePatchWindowLoad.savedOrigin <
          bn-3*(NativeEditFringes.left op name ((sequence dec (form x)).take i)).toList.length+idx := by
        have hb := hin.newBeyond
        simp [DualPatchFringes.scratch] at hb
        rw [show NativePatchWindowLoad.savedOrigin = 155 from rfl]
        omega
      rw [memKeep _ (by omega)]
      exact hw idx hi
  have frame' : ∀z, kept U bo bn before.length after.length z →
      z ≠ NativePatchWindowLoad.savedOrigin → d'.mem z=s.mem z := by
    intro z hk hne
    rw [memKeep z hne]
    exact out.2.2.2.2.2 z hk
  have res : NativePrepareEditPatchBuffersExceptOrigin.Result op U i bo bn x dec name before after w side s d' := by
    refine ⟨?_, ?_, rec', ?_, oldSpan', newSpan', frame'⟩
    · exact (out.1).trans rfl
    · exact (out.2.1).trans rfl
    · change d'.mem NativePatchWindowLoad.savedOrigin = NativePrepareEditPatchBuffers.origin op x dec i
      simp [d', NativePatchWindowLoad.savedOrigin, NativePrepareEditPatchBuffers.origin]
      exact h50origin
  refine ⟨?_, ⟨kd+1, d', ?_, evalC, res⟩⟩
  · simpa [C, NativePrepareEditPatchBuffers.program, Cmd.room] using And.intro roomDual loadSpec.2.2.2
  · dsimp [NativePrepareEditPatchBuffers.budget] at hcost ⊢
    omega
