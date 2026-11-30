-- Prove2me | solution 1 for GaussianMeasure.integrable_sq_eval_stdGaussianPi
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:43:14.648484+00:00
-- url     : https://prove2.me/submissions/b615ebf8-23a3-45bf-808a-e5e8d3f630ac

import Definitions.hex_12.hex_50.Def_SLT_MeasureInfrastructure
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.Basic
import Definitions.hex_93.hex_04.Def_SLT_GaussianMeasure
import Theorems.hex_aa.hex_7c.Thm_GaussianMeasure_integrable_exp_mul_eval_stdGaussianPi

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Finset BigOperators
open GaussianMeasure
variable {n : ℕ}
namespace GaussianMeasure
theorem _root_.solution (i : Fin n) :
    Integrable (fun w : Fin n → ℝ => (w i) ^ 2) (stdGaussianPi n) := by
  have h_exp_pos : Integrable (fun w : Fin n → ℝ => exp (w i)) (stdGaussianPi n) := by
    have h := integrable_exp_mul_eval_stdGaussianPi i 1
    convert h using 1; ext w; ring_nf
  have h_exp_neg : Integrable (fun w : Fin n → ℝ => exp (-(w i))) (stdGaussianPi n) := by
    have h := integrable_exp_mul_eval_stdGaussianPi i (-1)
    convert h using 1; ext w; ring_nf
  -- Use the bound |x|^p ≤ (p/t)^p * max(exp(t*x), exp(-t*x))
  -- With p=2, t=1: |x|² ≤ 4 * max(exp(x), exp(-x)) ≤ 4 * (exp(x) + exp(-x))
  apply Integrable.mono' ((h_exp_pos.add h_exp_neg).const_mul 4)
  · exact ((measurable_pi_apply i).pow_const 2).aestronglyMeasurable
  · filter_upwards with w
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    simp only [Pi.add_apply]
    have h_bound : |w i|^2 ≤ 4 * max (exp (w i)) (exp (-(w i))) := by
      have := ProbabilityTheory.rpow_abs_le_mul_max_exp_of_pos (w i) (p := 2) (t := 1)
        (by norm_num : (0 : ℝ) ≤ 2) (by norm_num : (0 : ℝ) < 1)
      simp only [div_one, one_mul, neg_mul] at this
      convert this using 2 <;> norm_num
    have h_max_le : max (exp (w i)) (exp (-(w i))) ≤ exp (w i) + exp (-(w i)) := by
      rcases le_or_gt (exp (w i)) (exp (-(w i))) with h | h
      · simp only [max_eq_right h]; linarith [Real.exp_pos (w i)]
      · simp only [max_eq_left (le_of_lt h)]; linarith [Real.exp_pos (-(w i))]
    calc (w i) ^ 2 = |w i| ^ 2 := by rw [sq_abs]
      _ ≤ 4 * max (exp (w i)) (exp (-(w i))) := h_bound
      _ ≤ 4 * (exp (w i) + exp (-(w i))) := by linarith [h_max_le]
end GaussianMeasure
