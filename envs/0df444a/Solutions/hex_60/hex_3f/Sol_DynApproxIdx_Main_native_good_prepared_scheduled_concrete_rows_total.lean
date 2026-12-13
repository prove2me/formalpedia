-- Prove2me | solution 1 for DynApproxIdx.Main.native_good_prepared_scheduled_concrete_rows_total
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-13T03:16:32.717651+00:00
-- url     : https://prove2.me/submissions/694cb429-1824-4b3d-8630-bf3fe6e04016

import Definitions.hex_a1.hex_f1.Def_DynApproxIdx_Main_NativeGoodPreparedScheduledConcreteRowsTotal
import Theorems.hex_7a.hex_19.Thm_DynApproxIdx_Main_native_good_prepared_patch_schedule_bounds
import Theorems.hex_a4.hex_ee.Thm_DynApproxIdx_Main_native_scheduled_concrete_rows_total

open DynApproxIdx.Main
open NativeGoodPreparedScheduledConcreteRowsTotal NativeGoodPreparedPatchScheduleBounds
open NativeGoodTextImage NativeParseLevelsNoLetter NativeGoodTextPatchSchedule
open NativeLetterIngress NativeStartEditDirectory NativeParsePatchSchedule
open NativeScheduledConcreteRowsTotal NativeExecuteEditLayer NativeReplacementTree
open NativeEditLayerMeaning NativeFaithfulExtend NativeNumericFormation NativeMeasuredSplice
open FixedScaleController (PassRow)

theorem solution : NativeGoodPreparedScheduledConcreteRowsTotal.Spec := by
  intro w sc M X E N C D H U ops arenas es ts coins m image
  intro R B top wb bo bn row rb i t L e s u d words L' prepared
  obtain ⟨parseTop, rows, xs, dones, decs, names, hImage, hSchedule⟩ :=
    native_good_prepared_patch_schedule_bounds w sc M X E N C D H U ops arenas es ts coins m
      image R B top wb bo bn row rb i t L e s u d words L' prepared
  rcases hSchedule with ⟨_, hSchedule⟩
  refine ⟨parseTop, rows, xs, dones, decs, names, hImage, ?_⟩
  intro p so sn wo wn root Lmid Lnew c z hop htree haligned hemitted
  let trees := NativeGoodTextPatchSchedule.measuredAt ops D H parseTop U rows xs decs names
  let initial := NativeLetterIngress.Cut e i (NativeLetterIngress.editLetter e ts i)
  have holdBound : ∀ j, j < H → (NativeParsePatchSchedule.patchAt ops trees initial (j+1)).old.length ≤ initial.old.length + 2*(j+1) := by
    intro j hj
    have hs := (hSchedule (j+1) (by omega)).2.1
    simpa [trees, initial] using hs
  have hnewBound : ∀ j, j < H → (NativeParsePatchSchedule.patchAt ops trees initial (j+1)).new.length ≤ initial.new.length + 2*(j+1) := by
    intro j hj
    have hs := (hSchedule (j+1) (by omega)).2.2
    simpa [trees, initial] using hs
  have htotal := native_scheduled_concrete_rows_total H initial.old.length initial.new.length
    ops trees initial p so sn wo wn root Lmid Lnew c z hop htree haligned hemitted holdBound hnewBound
  simpa [initial] using htotal
