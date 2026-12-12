-- Prove2me | solution 1 for DynApproxIdx.Main.native_good_prepared_patch_schedule_bounds
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-12T09:06:41.645753+00:00
-- url     : https://prove2.me/submissions/28cb1077-9993-436a-91ae-fd3f0ef931d6

import Definitions.hex_c5.hex_96.Def_DynApproxIdx_Main_NativeGoodPreparedPatchScheduleBounds
import Theorems.hex_10.hex_52.Thm_DynApproxIdx_Main_native_parse_patch_schedule
import Theorems.hex_ed.hex_d4.Thm_DynApproxIdx_Main_native_decode_measured_edit_tree

open DynApproxIdx.Main
open DynApproxIdx.Main.NativeGoodPreparedPatchScheduleBounds DynApproxIdx.Main.NativeGoodTextImage DynApproxIdx.Main.NativeGoodPairedImage DynApproxIdx.Main.NativeParseLevelsNoLetter
open DynApproxIdx.Main.NativeGoodTextPatchSchedule DynApproxIdx.Main.NativeLetterIngress DynApproxIdx.Main.NativeStartEditDirectory
open DynApproxIdx.Main.NativeExecuteEditLayer DynApproxIdx.Main.NativeFinishEditPatch DynApproxIdx.Main.NativeEditLayerMeaning DynApproxIdx.Main.NativeDecodeEditTree
open DynApproxIdx.Main.NativeParsePatchSchedule DynApproxIdx.Main.NativeNumericFormation DynApproxIdx.Main.NativeMeasuredSplice DynApproxIdx.Main.NativeEditFringes
open DynApproxIdx.Main.DualPatchFringes DynApproxIdx.Main.OrderedNameTable DynApproxIdx.Main.MeasuredSequence DynApproxIdx.Main.MeasuredParseEndpoints
open DynApproxIdx.Main.FixedScaleController (PassRow)

theorem solution : DynApproxIdx.Main.NativeGoodPreparedPatchScheduleBounds.Spec := by
  intro w sc M X E N C D H U passes arenas es ts coins m image
    R B top wb bo bn row rb i t L e s u d words L' prepared
  rcases image with ⟨paired, parseTop, rows, xs, dones, decs, names, parsed, high, represents⟩
  rcases parsed with ⟨⟨physical, family⟩, nonletter⟩
  let trees : ℕ → Seq ParseSymbol Info :=
    measuredAt passes D H parseTop U rows xs decs names
  have treeFacts : ∀ j, j < H →
      Sound (MeasuredParseEndpoints.ops (passes j)) (trees j) ∧
      flatten (trees j) = NativeGoodTextImage.levelText passes (ts.map ParseSymbol.letter) j := by
    intro j hj
    let p := shell (passes j) D H parseTop U j (rows j) (xs j) (decs j) (names j)
    have decoded := (native_decode_measured_edit_tree).1 p (xs j) (family j hj)
    refine ⟨?_, ?_⟩
    · simpa [trees, measuredAt, p, shell, NativeEditLayerMeaning.asMeasured] using decoded.1
    · rw [show trees j = NativeEditLayerMeaning.asMeasured p (xs j) by
        simp [trees, measuredAt, p, shell]]
      rw [decoded.2]
      exact represents j hj
  let initial := NativeLetterIngress.Cut e i (NativeLetterIngress.editLetter e ts i)
  have appliesInitial : LocalParseSplice.applies initial (ts.map ParseSymbol.letter)
      (((e.operation i).apply ts).map ParseSymbol.letter) := by
    simpa [initial] using prepared.entered.edit
  have schedule := native_parse_patch_schedule H passes trees (ts.map ParseSymbol.letter)
    (((e.operation i).apply ts).map ParseSymbol.letter) initial appliesInitial treeFacts
  refine ⟨parseTop, rows, xs, dones, decs, names, ⟨⟨physical, family⟩, nonletter⟩, represents, ?_⟩
  intro j hj
  simpa [trees, measuredAt, initial] using schedule j hj

