-- Prove2me | solution 1 for DynApproxIdx.Main.native_parse_patch_lift
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-12T08:39:06.92057+00:00
-- url     : https://prove2.me/submissions/1a36c8ca-d31b-4672-86ab-9f9fa461e4b5

import Definitions.hex_96.hex_d0.Def_DynApproxIdx_Main_NativeParsePatchLift
import Theorems.hex_40.hex_10.Thm_DynApproxIdx_Main_measured_recompression_edit

open DynApproxIdx.Main
open DynApproxIdx.Main.LocalParseSplice DynApproxIdx.Main.MeasuredSequence DynApproxIdx.Main.NativeParsePatchLift

set_option maxHeartbeats 4200000 in

theorem solution : DynApproxIdx.Main.NativeParsePatchLift.Spec := by
  intro f t p x y hsound hflat happly
  let step := levelStep f t p
  let layers : List Layer := [(f,t)]
  have repr : represents layers x := by
    simp [layers, represents, hsound, hflat]
  have h := measured_recompression_edit layers x y p repr happly
  rcases h with ⟨passes, result, change, deltaSize, bound⟩
  have treeRep : represents [(f,step.1)] y := by
    simpa [layers, step, levelStep, update] using result
  have resultTree : flatten step.1 = y := treeRep.2.1
  have sizes : step.2.old.length ≤ p.old.length + 2 ∧
      step.2.new.length ≤ p.new.length + 2 := by
    have hb := bound 1 (by simp [layers, deltas])
    simpa [layers, deltas, step, levelStep] using hb
  have app : applies step.2 (f.apply x) (f.apply y) := by
    simpa [layers, step, levelStep, update, IndexedFragmentKeys.topLayer] using change
  simpa [step] using ⟨resultTree, sizes.1, sizes.2, app⟩

