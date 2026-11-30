-- Prove2me | solution 1 for GaussianMeasure.linear_centered_tail_bound_stdGaussianPi
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:15:44.861157+00:00
-- url     : https://prove2.me/submissions/6ffb82d6-86f1-4440-8892-c8ca374e25aa

import Definitions.hex_12.hex_50.Def_SLT_MeasureInfrastructure
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.Basic
import Definitions.hex_93.hex_04.Def_SLT_GaussianMeasure
import Theorems.hex_ac.hex_70.Thm_GaussianMeasure_linear_tail_bound_stdGaussianPi
import Theorems.hex_db.hex_12.Thm_GaussianMeasure_integral_linear_stdGaussianPi_eq_zero

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Finset BigOperators
open GaussianMeasure
variable {n : ℕ}
namespace GaussianMeasure
theorem _root_.solution (a : Fin n → ℝ) (u : ℝ)
    (hu : 0 < u) (ha : 0 < ∑ i, (a i)^2) :
    (stdGaussianPi n
      {w | u ≤ (∑ i, a i * w i) - ∫ w', ∑ i, a i * w' i ∂(stdGaussianPi n)}).toReal ≤
      exp (-u^2 / (2 * ∑ i, (a i)^2)) := by
  rw [integral_linear_stdGaussianPi_eq_zero]
  simp only [sub_zero]
  exact linear_tail_bound_stdGaussianPi a u hu ha
end GaussianMeasure
