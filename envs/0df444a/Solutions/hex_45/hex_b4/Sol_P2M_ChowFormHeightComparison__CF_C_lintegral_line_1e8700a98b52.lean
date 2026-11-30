-- Prove2me | solution 1 for P2M_ChowFormHeightComparison__CF_C_lintegral_line_1e8700a98b52
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T17:59:45.934327+00:00
-- url     : https://prove2.me/submissions/7eb65e57-a48c-42db-b4d7-3a88ce0cb0c1

import Definitions.hex_84.hex_d5.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PConeMapArea
import Definitions.hex_df.hex_6e.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PConeMapAreaOne
import Definitions.hex_1a.hex_65.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PAreaFormulaInj
import Definitions.hex_2c.hex_ba.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PAreaFormulaInjSet
import Definitions.hex_b9.hex_8b.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PAreaFormulaLocal
import Definitions.hex_86.hex_f2.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PChartGramMA
import Definitions.hex_9c.hex_96.Def_ReciprocityTheory_L2DbarEstimates_PlurisubharmonicCharts_CmpbHessAtAddConst
import Definitions.hex_97.hex_68.Def_Development_WeilBound_CoreStatements_MinimalPrimeDimensions_IntegralBallPow
import Theorems.hex_b7.hex_ab.Thm_P2M_ChowFormHeightComparison__CF_C_integral_ball_pow_d669b007c23b
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_ae.hex_aa.Thm_ReciprocityTheory_L2DbarEstimates_CkR_ofReal
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open MeasureTheory GroundTheory.Heights₂.Heights Metric Set Filter Topology Matrix
open ReciprocityTheory.L2DbarEstimates (V cHess wd wdb bas)
open ReciprocityTheory.ChartRestriction.G.Geo (cxHessian maDensity)
open scoped ENNReal ComplexOrder
open ChowFormHeightComparison₂ ChowFormHeightComparison₂.CF ChowFormHeightComparison₂.CF.C
namespace ChowFormHeightComparison₂.CF.C
theorem _root_.solution {e n : ℕ} {F : EuclideanSpace ℂ (Fin n) → ℝ≥0∞} (hF : ∀ t : ℂ, t ≠ 0 → ∀ x, F (t • x) = F x)
    {w : EuclideanSpace ℂ (Fin n)} (hw : w ≠ 0) {G : ℝ} (hG : 0 ≤ G) :
    ∫⁻ t : ℂ, (ball (0 : EuclideanSpace ℂ (Fin n)) 1).indicator F (t • w) * ENNReal.ofReal (‖t‖ ^ (2 * e) * G) =
      ENNReal.ofReal (Real.pi ^ (e + 1) / ((e + 1).factorial : ℝ)) *
        (F w * ENNReal.ofReal ((e.factorial : ℝ) / Real.pi ^ e * G / ‖w‖ ^ (2 * (e + 1)))) := by
  have hn : 0 < ‖w‖ := norm_pos_iff.2 hw
  have hae : (fun t : ℂ => (ball (0 : EuclideanSpace ℂ (Fin n)) 1).indicator F (t • w) *
      ENNReal.ofReal (‖t‖ ^ (2 * e) * G)) =ᵐ[volume] fun t => F w * (ENNReal.ofReal G *
        ENNReal.ofReal ((ball (0 : ℂ) ‖w‖⁻¹).indicator (fun t => ‖t‖ ^ (2 * e)) t)) := by
    have h0 : ∀ᵐ t : ℂ, t ≠ 0 := by simp [ae_iff]
    filter_upwards [h0] with t ht
    have hiff : t • w ∈ ball (0 : EuclideanSpace ℂ (Fin n)) 1 ↔ t ∈ ball (0 : ℂ) ‖w‖⁻¹ := by
      rw [mem_ball_zero_iff, mem_ball_zero_iff, norm_smul, ← one_div, lt_div_iff₀ hn]
    by_cases h : t ∈ ball (0 : ℂ) ‖w‖⁻¹
    · rw [indicator_of_mem h, indicator_of_mem (hiff.2 h), hF t ht, mul_comm _ G, ENNReal.ofReal_mul hG]
    · rw [indicator_of_notMem h, indicator_of_notMem (mt hiff.1 h)]
      simp
  have hm : Measurable fun t : ℂ => ENNReal.ofReal ((ball (0 : ℂ) ‖w‖⁻¹).indicator (fun t => ‖t‖ ^ (2 * e)) t) :=
    ENNReal.measurable_ofReal.comp ((measurable_norm.pow_const _).indicator measurableSet_ball)
  have hint : Integrable ((ball (0 : ℂ) ‖w‖⁻¹).indicator fun t => ‖t‖ ^ (2 * e)) :=
    (integrable_indicator_iff measurableSet_ball).2
      (((continuous_norm.pow _).continuousOn.integrableOn_compact (isCompact_closedBall _ _)).mono_set
        ball_subset_closedBall)
  rw [lintegral_congr_ae hae, lintegral_const_mul _ (hm.const_mul _), lintegral_const_mul _ hm,
    ← ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun t => indicator_nonneg (fun _ _ => by positivity) t),
    integral_ball_pow e (inv_nonneg.2 hn.le), ← ENNReal.ofReal_mul hG, mul_left_comm (ENNReal.ofReal _) (F w),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  have := Real.pi_pos
  rw [Nat.factorial_succ, inv_pow]
  push_cast
  field_simp
  ring
end ChowFormHeightComparison₂.CF.C
