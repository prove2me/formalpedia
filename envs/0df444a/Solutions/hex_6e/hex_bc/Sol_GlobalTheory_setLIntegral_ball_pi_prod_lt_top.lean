-- Prove2me | solution 1 for GlobalTheory.setLIntegral_ball_pi_prod_lt_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T19:47:02.473134+00:00
-- url     : https://prove2.me/submissions/c5c8fcbd-3d15-48d5-9b3a-d3c36de833ae

import Mathlib
import Definitions.hex_95.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LintegralFintypeProdEqProd
import Definitions.hex_12.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProductIntegralFinite
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_0f.hex_e6.Thm_GlobalTheory_RestrMeas_lintegral_fin_prod_eq_prod


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution {e : ℕ} (r : ℝ) (f : Fin e → ℂ → ENNReal)
    (hf : ∀ k, Measurable (f k)) (hfin : ∀ k, ∫⁻ u in Metric.ball (0 : ℂ) r, f k u < ⊤) :
    ∫⁻ z in Metric.ball (0 : Fin e → ℂ) r, ∏ k, f k (z k) < ⊤ := by
  have hle : ∫⁻ z in Metric.ball (0 : Fin e → ℂ) r, ∏ k, f k (z k) ≤
      ∫⁻ z : Fin e → ℂ, ∏ k, (Metric.ball (0 : ℂ) r).indicator (f k) (z k) := by
    rw [← lintegral_indicator Metric.isOpen_ball.measurableSet]
    refine lintegral_mono fun z => ?_
    by_cases hz : z ∈ Metric.ball (0 : Fin e → ℂ) r
    · rw [Set.indicator_of_mem hz]
      refine le_of_eq (Finset.prod_congr rfl fun k _ => ?_)
      have hk : z k ∈ Metric.ball (0 : ℂ) r := by
        rw [Metric.mem_ball, dist_zero_right] at hz ⊢
        exact lt_of_le_of_lt (norm_le_pi_norm z k) hz
      rw [Set.indicator_of_mem hk]
    · rw [Set.indicator_of_notMem hz]
      exact zero_le
  refine lt_of_le_of_lt hle ?_
  rw [volume_pi, GlobalTheory.RestrMeas.lintegral_fin_prod_eq_prod
    (fun k => ((hf k).indicator Metric.isOpen_ball.measurableSet).aemeasurable)]
  refine ENNReal.prod_lt_top fun k _ => ?_
  rw [lintegral_indicator Metric.isOpen_ball.measurableSet]
  exact hfin k
end GlobalTheory
