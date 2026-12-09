-- Prove2me | solution 1 for Noba2021.Bridges.cosineMixedKernelLower
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T14:35:41.112857+00:00
-- url     : https://prove2.me/submissions/21e85b5f-160f-4858-8383-6a6c5333ccc4

import Theorems.hex_6e.hex_18.Thm_Noba2021_Bridges_truncatedCosineMomentLower
import Mathlib
open MeasureTheory Set Filter
open scoped ENNReal
set_option autoImplicit false

theorem solution :
    ∃ c : ℝ, 0 < c ∧ ∀ x : ℝ, ENNReal.ofReal (c * min (x^2) |x|) ≤
      ∫⁻ t in Ioc (0:ℝ) 1, ENNReal.ofReal ((1-Real.cos (t*x))/t^2) ∂volume := by
  let c₁ := (1-Real.cos (1/2))/2
  let c₂ := 2/Real.pi^2
  have hc₁ : 0 < c₁ := by
    have hh := Real.cos_lt_cos_of_nonneg_of_le_pi (show (0:ℝ) ≤ 0 by norm_num)
      (show (1/2:ℝ) ≤ Real.pi by linarith [Real.pi_gt_three])
      (show (0:ℝ) < 1/2 by norm_num)
    simp only [Real.cos_zero] at hh
    dsimp [c₁]
    linarith
  have hc₂ : 0 < c₂ := by dsimp [c₂]; positivity
  refine ⟨min c₁ c₂,lt_min hc₁ hc₂,fun x => ?_⟩
  rcases le_or_gt 1 |x| with h | h
  · have hh : |x| ≤ x^2 := by rw [← sq_abs]; nlinarith
    rw [min_eq_right hh]
    exact (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (min_le_left _ _) (abs_nonneg _))).trans
      (Noba2021.Bridges.truncatedCosineMomentLower x h)
  · have hh : x^2 ≤ |x| := by rw [← sq_abs]; nlinarith [abs_nonneg x]
    rw [min_eq_left hh]
    apply le_trans _ (show (∫⁻ _ in Ioc (0:ℝ) 1, ENNReal.ofReal (c₂*x^2)) ≤ _ from by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      apply ENNReal.ofReal_le_ofReal
      rw [le_div_iff₀ (sq_pos_of_pos ht.1)]
      have hxt : |t*x| ≤ Real.pi := by
        rw [abs_mul,abs_of_pos ht.1]
        exact (mul_le_one₀ ht.2 (abs_nonneg _) h.le).trans (by linarith [Real.pi_gt_three])
      have hB := Real.cos_le_one_sub_mul_cos_sq hxt
      dsimp [c₂]
      nlinarith)
    rw [lintegral_const, Measure.restrict_apply_univ,Real.volume_Ioc]
    norm_num
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _))
