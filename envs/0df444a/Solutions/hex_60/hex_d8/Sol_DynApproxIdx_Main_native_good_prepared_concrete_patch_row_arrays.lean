-- Prove2me | solution 1 for DynApproxIdx.Main.native_good_prepared_concrete_patch_row_arrays
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-13T03:28:47.926067+00:00
-- url     : https://prove2.me/submissions/e763d280-c03f-45d8-906e-5fb8ecd27653

import Definitions.hex_6d.hex_7b.Def_DynApproxIdx_Main_NativeGoodPreparedConcretePatchRowArrays
import Theorems.hex_7a.hex_19.Thm_DynApproxIdx_Main_native_good_prepared_patch_schedule_bounds
import Theorems.hex_cb.hex_6f.Thm_DynApproxIdx_Main_native_scheduled_concrete_row_arrays

open DynApproxIdx.Main
open NativeGoodPreparedConcretePatchRowArrays NativeGoodPreparedPatchScheduleBounds
open NativeGoodTextImage NativeParseLevelsNoLetter NativeGoodTextPatchSchedule
open NativeLetterIngress NativeStartEditDirectory NativeScheduledConcreteRowArrays
open NativeNumericFormation NativeMeasuredSplice FixedScaleController

theorem solution : NativeGoodPreparedConcretePatchRowArrays.Spec := by
  intro w sc M X E N C D H U ops arenas es ts coins m image
  intro R B top wb bo bn row rb i t L e s u d words L' prepared
  obtain ⟨parseTop, rows, xs, dones, decs, names, hImage, _⟩ :=
    native_good_prepared_patch_schedule_bounds w sc M X E N C D H U ops arenas es ts coins m
      image R B top wb bo bn row rb i t L e s u d words L' prepared
  refine ⟨parseTop, rows, xs, dones, decs, names, hImage, ?_⟩
  intro p Lmid Lnew so sn wo wn root c z baseOld baseNew hdec hbaseOld hbaseNew hPlans
  let trees := NativeGoodTextPatchSchedule.measuredAt ops D H parseTop U rows xs decs names
  let initial := NativeLetterIngress.Cut e i (NativeLetterIngress.editLetter e ts i)
  simpa [trees, initial] using
    (native_scheduled_concrete_row_arrays H ops trees initial decs p Lmid Lnew so sn wo wn root
      c z baseOld baseNew hdec hbaseOld hbaseNew hPlans)
