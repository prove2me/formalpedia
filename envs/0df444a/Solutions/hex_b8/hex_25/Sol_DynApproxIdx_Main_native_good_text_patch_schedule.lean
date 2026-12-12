-- Prove2me | solution 1 for DynApproxIdx.Main.native_good_text_patch_schedule
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-12T08:48:34.676833+00:00
-- url     : https://prove2.me/submissions/f86f79b6-b728-4579-b9ec-e8f3a49232ab

import Definitions.hex_b4.hex_f6.Def_DynApproxIdx_Main_NativeGoodTextPatchSchedule
import Theorems.hex_10.hex_52.Thm_DynApproxIdx_Main_native_parse_patch_schedule
import Theorems.hex_ed.hex_d4.Thm_DynApproxIdx_Main_native_decode_measured_edit_tree

open DynApproxIdx.Main
open DynApproxIdx.Main.NativeGoodTextPatchSchedule DynApproxIdx.Main.NativeGoodTextImage DynApproxIdx.Main.NativeParseLevelsNoLetter
open DynApproxIdx.Main.NativeExecuteEditLayer DynApproxIdx.Main.NativeFinishEditPatch DynApproxIdx.Main.NativeEditLayerMeaning DynApproxIdx.Main.NativeDecodeEditTree
open DynApproxIdx.Main.NativeParsePatchSchedule DynApproxIdx.Main.NativeNumericFormation DynApproxIdx.Main.NativeMeasuredSplice DynApproxIdx.Main.NativeEditFringes
open DynApproxIdx.Main.DualPatchFringes DynApproxIdx.Main.OrderedNameTable DynApproxIdx.Main.MeasuredSequence DynApproxIdx.Main.MeasuredParseEndpoints

theorem solution : DynApproxIdx.Main.NativeGoodTextPatchSchedule.Spec := by
  intro w D H top U passes arenas rows xs dones decs names m source image represents
  rcases image with ⟨imageSound, _⟩
  rcases imageSound with ⟨_, family⟩
  let trees : ℕ → Seq ParseSymbol Info :=
    measuredAt passes D H top U rows xs decs names
  have treeFacts : ∀ j, j < H →
      Sound (MeasuredParseEndpoints.ops (passes j)) (trees j) ∧
      flatten (trees j) = NativeGoodTextImage.levelText passes source j := by
    intro j hj
    let p := shell (passes j) D H top U j (rows j) (xs j) (decs j) (names j)
    have decoded := (native_decode_measured_edit_tree).1 p (xs j) (family j hj)
    refine ⟨?_, ?_⟩
    · simpa [trees, measuredAt, p, shell, NativeEditLayerMeaning.asMeasured] using decoded.1
    · rw [show trees j = NativeEditLayerMeaning.asMeasured p (xs j) by
        simp [trees, measuredAt, p, shell]]
      rw [decoded.2]
      exact represents j hj
  intro after initial happly j hj
  simpa [trees] using native_parse_patch_schedule H passes trees source after initial happly treeFacts j hj |>.1

