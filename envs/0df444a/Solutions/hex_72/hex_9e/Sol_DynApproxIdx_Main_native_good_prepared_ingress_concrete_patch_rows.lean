-- Prove2me | solution 1 for DynApproxIdx.Main.native_good_prepared_ingress_concrete_patch_rows
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-13T03:37:05.245661+00:00
-- url     : https://prove2.me/submissions/a6f40b78-175b-4788-bc91-34847a9e0e76

import Definitions.hex_ff.hex_ba.Def_DynApproxIdx_Main_NativeGoodPreparedIngressConcretePatchRows
import Theorems.hex_7a.hex_19.Thm_DynApproxIdx_Main_native_good_prepared_patch_schedule_bounds
import Theorems.hex_cb.hex_6f.Thm_DynApproxIdx_Main_native_scheduled_concrete_row_arrays

open DynApproxIdx.Main
open NativeGoodPreparedIngressConcretePatchRows NativeGoodPreparedPatchScheduleBounds
open NativeGoodTextImage NativeParseLevelsNoLetter NativeGoodTextPatchSchedule
open NativeLetterIngress NativeStartEditDirectory NativeScheduledConcreteRowArrays
open NativeNumericFormation NativeMeasuredSplice FixedScaleController

theorem solution : NativeGoodPreparedIngressConcretePatchRows.Spec := by
  intro w sc M X E N C D H U ops arenas es ts coins m image
  intro R B top wb bo bn row rb i t L e s u d words L' prepared
  obtain ⟨parseTop, rows, xs, dones, decs, names, hImage, _⟩ :=
    native_good_prepared_patch_schedule_bounds w sc M X E N C D H U ops arenas es ts coins m
      image R B top wb bo bn row rb i t L e s u d words L' prepared
  refine ⟨parseTop, rows, xs, dones, decs, names, hImage, ?_⟩
  intro p Lmid Lnew so sn wo wn root c z hletter hdec hPlans
  let trees := NativeGoodTextPatchSchedule.measuredAt ops D H parseTop U rows xs decs names
  let initial := NativeLetterIngress.Cut e i (NativeLetterIngress.editLetter e ts i)
  let id := u.mem 56
  let itemRow : NativeReplacementTree.Row := (NumericParsePass.Item.keep id, id)
  let baseOld := List.replicate e.oldLength itemRow
  let baseNew := List.replicate e.newLength itemRow
  have hletter' : decs 0 id = ParseSymbol.letter (NativeLetterIngress.editLetter e ts i) := by
    simpa [id] using hletter
  have hbaseOld : baseOld.map (fun r => decs 0 r.2) = initial.old := by
    cases e <;> simp [baseOld, itemRow, id, initial, NativeLetterIngress.Cut,
      NativeLetterIngress.Edit.oldLength, NativeLetterIngress.Edit.newLength, hletter']
  have hbaseNew : baseNew.map (fun r => decs 0 r.2) = initial.new := by
    cases e <;> simp [baseNew, itemRow, id, initial, NativeLetterIngress.Cut,
      NativeLetterIngress.Edit.oldLength, NativeLetterIngress.Edit.newLength, hletter']
  simpa [trees, initial] using
    (native_scheduled_concrete_row_arrays H ops trees initial decs p Lmid Lnew so sn wo wn root
      c z baseOld baseNew hdec hbaseOld hbaseNew hPlans)
