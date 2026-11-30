-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Giv.oc_rLoc_ge
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T08:57:51.408884+00:00
-- url     : https://prove2.me/submissions/1485d229-4cf4-4798-aef5-0a2dfe4e5268

import Mathlib
import Definitions.hex_d6.hex_3c.Def_ReciprocityTheory_AnalyticForms_LeviForms_RegGlue
import Definitions.hex_4a.hex_b9.Def_ReciprocityTheory_AnalyticForms_LeviForms_RegChartC
import Definitions.hex_3c.hex_fa.Def_ReciprocityTheory_AnalyticForms_LeviForms_TailCut
import Definitions.hex_a1.hex_d2.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LocalPshRegularizationLogBoundStatement
import Definitions.hex_58.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LocalRegularizationGradientBoundStatement
import Definitions.hex_51.hex_83.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MollifyConvergesC2Rate
import Definitions.hex_77.hex_3c.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LocalLeviPshRegularization
import Theorems.hex_d7.hex_76.Thm_ReciprocityTheory_AnForm_P_RegularChartScaling_norm_coord_le_of_ball
import Theorems.hex_08.hex_6d.Thm_ReciprocityTheory_AnForm_P_RegularChartScaling_rLoc_ge


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Metric Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.AnForm.M.FinHolAtlas
open scoped ContDiff
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Giv
variable {D : ℕ}
namespace GlobalTheory.CompanionTheory.Ar.Giv
theorem _root_.solution (S : Finset (Fin D)) (m : Fin D → ℕ) {z : Fin D → ℂ}
    (hz : z ∈ ball (0 : Fin D → ℂ) (3 / 2)) :
    1 ≤ rLoc S m z ∧ 1 ≤ Real.log (rLoc S m z) := by
  have h := RegularChartScaling.rLoc_ge S m
    (RegularChartScaling.norm_coord_le_of_ball (R := 3 / 2) (by norm_num) hz)
  have he1 : 1 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  refine ⟨he1.trans h, ?_⟩
  have := Real.log_le_log (Real.exp_pos 1) h
  rwa [Real.log_exp] at this
end GlobalTheory.CompanionTheory.Ar.Giv
