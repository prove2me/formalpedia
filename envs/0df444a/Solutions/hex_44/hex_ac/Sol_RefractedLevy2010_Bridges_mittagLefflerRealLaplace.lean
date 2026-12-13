-- Prove2me | solution 1 for RefractedLevy2010.Bridges.mittagLefflerRealLaplace
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T14:09:59.986867+00:00
-- url     : https://prove2.me/submissions/53d2d5a1-742e-4de1-b2c7-58ca70685b44

import Mathlib
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Theorems.hex_a9.hex_cc.Thm_RefractedLevy2010_Bridges_mittagLefflerLaplaceTerms

open MeasureTheory Set Filter Real NNReal RefractedLevy2010
open scoped ENNReal Topology
noncomputable section

theorem solution (β c θ : ℝ) (hβ : 0 < β) (hθ : 0 < θ) (h : |c| < θ^β) :
    IntegrableOn (fun t => exp (-θ*t)*mittagLeffler β (-c*t^β)) (Ioi 0) ∧
    (∫ t in Ioi (0 : ℝ),exp (-θ*t)*mittagLeffler β (-c*t^β)) =
      θ⁻¹ * (1+c/(θ^β))⁻¹ := by
  let μ := volume.restrict (Ioi (0:ℝ))
  let f (n : ℕ) (t : ℝ) := exp (-θ*t)*((-c*t^β)^n / Gamma (β*(n:ℝ)+1))
  let F (t : ℝ) := exp (-θ*t)*mittagLeffler β (-c*t^β)
  have hθβ : 0 < θ^β := Real.rpow_pos_of_pos hθ _
  have hf n := Bridges.mittagLefflerLaplaceTerms β c θ hβ hθ n
  have hfi (n : ℕ) : Integrable (f n) μ := (hf n).1
  have hF : F = fun t => ∑' n, f n t := by
    funext t
    dsimp only [F,mittagLeffler,f]
    rw [_root_.tsum_mul_left]
  have hAbs : |(|c|/θ^β)| < 1 := by
    rw [abs_of_nonneg (div_nonneg (abs_nonneg _) hθβ.le),div_lt_one hθβ]
    exact h
  have hAbsEq : (fun n => ∫ t,‖f n t‖ ∂μ) = fun n => θ⁻¹*(|c|/θ^β)^n :=
    funext (fun n => (hf n).2.2)
  have hSum : Summable (fun n => ∫ t,‖f n t‖ ∂μ) := by
    rw [hAbsEq]
    exact (summable_geometric_of_abs_lt_one hAbs).mul_left _
  have hn (i : ℕ) : (∫⁻ t, ‖f i t‖ₑ ∂μ) = ‖∫ t, ‖f i t‖ ∂μ‖ₑ := by
    have h0 : 0 ≤ ∫ t, ‖f i t‖ ∂μ := integral_nonneg (fun _ => norm_nonneg _)
    rw [Real.enorm_eq_ofReal h0,ofReal_integral_eq_lintegral_ofReal (hfi i).norm
      (Eventually.of_forall fun _ => norm_nonneg _)]
    simp only [ofReal_norm]
  have hfinite : (∑' i, ∫⁻ t, ‖f i t‖ₑ ∂μ) ≠ ⊤ := by
    rw [funext hn]
    exact ENNReal.tsum_coe_ne_top_iff_summable.2 (NNReal.summable_coe.1 hSum.abs)
  have hm (n : ℕ) : Measurable (f n) := by
    dsimp only [f]
    fun_prop
  have hFm : Measurable F := by
    rw [hF]
    exact Measurable.tsum hm
  refine ⟨⟨hFm.aestronglyMeasurable,?_⟩,?_⟩
  · change HasFiniteIntegral F μ
    rw [hasFiniteIntegral_iff_enorm,hF]
    exact lt_of_le_of_lt (lintegral_mono (fun _ => enorm_tsum_le_tsum_enorm))
      (by rw [lintegral_tsum (fun i => (hm i).enorm.aemeasurable)]
          exact hfinite.lt_top)
  · change (∫ t,F t ∂μ) = _
    rw [hF,← integral_tsum_of_summable_integral_norm hfi hSum]
    have hEq : (fun n => ∫ t,f n t ∂μ) = fun n => θ⁻¹*((-c)/θ^β)^n :=
      funext (fun n => (hf n).2.1)
    rw [hEq]
    rw [_root_.tsum_mul_left,tsum_geometric_of_norm_lt_one]
    · rw [neg_div,sub_neg_eq_add]
    · simpa only [Real.norm_eq_abs,abs_div,abs_neg,abs_of_pos hθβ] using (div_lt_one hθβ).mpr h
