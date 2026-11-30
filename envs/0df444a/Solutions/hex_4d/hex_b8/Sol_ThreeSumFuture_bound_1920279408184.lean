-- Prove2me | solution 1 for ThreeSumFuture.bound_1920279408184
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-11-28T10:45:49.596053+00:00
-- url     : https://prove2.me/submissions/6a9de5d8-35ee-416c-a4e4-c2f765810850
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_ee.hex_b1.Def_TrulySubcubicAPSP_SourceSpecification
import Theorems.hex_18.hex_b3.Thm_ThreeSumFuture_colored_kernel_1920279408184
import Theorems.hex_25.hex_d0.Thm_ThreeSum_WeightedGlobalFastProgramResources_meets_of_color
import Theorems.hex_8e.hex_0d.Thm_ThreeSum_WeightedGlobalFastProgramResources_polyNeed
import Theorems.hex_45.hex_80.Thm_ThreeSum_WeightedGlobalFastProgramBudget_full
import Theorems.hex_0c.hex_46.Thm_ThreeSum_TernarySolverEndBridge_hybrid_solves
import Theorems.hex_8f.hex_ad.Thm_ThreeSum_TernarySolverEndBridge_hybrid_polyNeed
import Theorems.hex_bc.hex_d0.Thm_ThreeSum_TernaryHybridCosts_timeUpTo_eventually
import Theorems.hex_84.hex_d8.Thm_ThreeSum_TernaryEndBridge_endStatement_of_solvers
import Mathlib.Tactic.NormNum

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 24000

open ThreeSum Light StageBounds

theorem solution : EndStatement.ThreeSum.SolvedInTime 1.920279408184 := by
  apply TernaryEndBridge.endStatement_of_solvers (by norm_num : (0 : ℚ) ≤ 1.920279408184)
  intro κ
  obtain ⟨m, b, p, K, cutoff, entry, color, colorNeed, colorTime, a,
    hm, hM, hb, hp, hneed, ha, hmargin, htime, hcolor⟩ :=
    ThreeSumFuture.colored_kernel_1920279408184 κ
  letI : Fact p.Prime := ⟨hp⟩
  let M := WeightedGlobalCoverScale.outputSize m
  let P := LightWeightedGlobalFastProgram.program M b p K κ color entry
  let main := LightWeightedGlobalFastProgram.mainEntry color
  let T := fun n => LightWeightedGlobalFastProgramProof.time M b p K κ (colorTime n) n
  let need := WeightedGlobalFastProgramResources.need M b p K κ colorNeed
  have hfast : TernarySolverEndBridge.FastExecution P main κ cutoff T need := by
    intro lim src n free depth x mem hcut hn hsrc hlimits hmem hx
    exact WeightedGlobalFastProgramResources.meets_of_color color colorNeed x mem hM hb hn
      (by omega) hlimits (hcolor x mem hcut hn hsrc hmem hx)
  have hpoly : PolyNeed need :=
    WeightedGlobalFastProgramResources.polyNeed hM hb κ hneed
  have hT : PowerBound T a :=
    WeightedGlobalFastProgramBudget.full hm hb htime ha
  exact ⟨TernaryHybridCore.program P main κ cutoff, P.length + 5,
    TernaryHybridCore.time T κ cutoff, TernaryHybridResources.need need κ cutoff,
    TernarySolverEndBridge.hybrid_solves hfast,
    TernarySolverEndBridge.hybrid_polyNeed hpoly κ cutoff,
    TernaryHybridCosts.timeUpTo_eventually hT ha hmargin κ cutoff⟩
