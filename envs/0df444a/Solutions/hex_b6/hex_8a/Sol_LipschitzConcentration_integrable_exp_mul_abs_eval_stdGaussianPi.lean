-- Prove2me | solution 1 for LipschitzConcentration.integrable_exp_mul_abs_eval_stdGaussianPi
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:17:46.511677+00:00
-- url     : https://prove2.me/submissions/c84b87c6-3259-49c6-819a-d589493a492c

import Definitions.hex_93.hex_04.Def_SLT_GaussianMeasure
import Definitions.hex_f8.hex_30.Def_SLT_LipschitzProperty
import Theorems.hex_aa.hex_7c.Thm_GaussianMeasure_integrable_exp_mul_eval_stdGaussianPi


set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Finset BigOperators Function
open LipschitzConcentration
variable {n : ℕ}
namespace LipschitzConcentration
theorem _root_.solution (t : ℝ) (i : Fin n) :
    Integrable (fun w : Fin n → ℝ => exp (t * |w i|)) (GaussianMeasure.stdGaussianPi n) := by
  -- exp(t * |x|) ≤ exp(t * x) + exp(-t * x) for all x
  have h_bound : ∀ w : Fin n → ℝ, exp (t * |w i|) ≤ exp (t * w i) + exp (-t * w i) := by
    intro w
    by_cases hx : 0 ≤ w i
    · rw [abs_of_nonneg hx]
      exact le_add_of_nonneg_right (le_of_lt (exp_pos _))
    · push Not at hx
      rw [abs_of_neg hx]
      have h_eq : exp (t * -w i) = exp (-t * w i) := by ring_nf
      rw [h_eq]
      exact le_add_of_nonneg_left (le_of_lt (exp_pos _))
  have h_sum_int : Integrable (fun w => exp (t * w i) + exp (-t * w i)) (GaussianMeasure.stdGaussianPi n) :=
    (GaussianMeasure.integrable_exp_mul_eval_stdGaussianPi i t).add
      (GaussianMeasure.integrable_exp_mul_eval_stdGaussianPi i (-t))
  apply Integrable.mono h_sum_int
  · exact (continuous_exp.comp (continuous_const.mul (continuous_abs.comp (continuous_apply i)))).aestronglyMeasurable
  · filter_upwards with w
    simp only [Real.norm_eq_abs, abs_exp]
    have h_sum_pos : 0 ≤ exp (t * w i) + exp (-t * w i) :=
      add_nonneg (le_of_lt (exp_pos _)) (le_of_lt (exp_pos _))
    rw [abs_of_nonneg h_sum_pos]
    exact h_bound w
end LipschitzConcentration
