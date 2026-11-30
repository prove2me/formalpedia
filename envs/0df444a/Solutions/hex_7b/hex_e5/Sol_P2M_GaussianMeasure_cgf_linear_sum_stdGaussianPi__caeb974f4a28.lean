-- Prove2me | solution 1 for P2M_GaussianMeasure_cgf_linear_sum_stdGaussianPi__caeb974f4a28
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:32:14.182346+00:00
-- url     : https://prove2.me/submissions/6080e57c-8e9b-4833-90d5-889a7de54473

import Definitions.hex_12.hex_50.Def_SLT_MeasureInfrastructure
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.Basic
import Definitions.hex_93.hex_04.Def_SLT_GaussianMeasure
import Theorems.hex_da.hex_33.Thm_GaussianMeasure_cgf_linear_sum_stdGaussianPi

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Finset BigOperators
open GaussianMeasure
variable {n : ℕ}
namespace GaussianMeasure
theorem _root_.solution (a : Fin n → ℝ) (t : ℝ) :
    cgf (fun w : Fin n → ℝ => ∑ i, a i * w i) (stdGaussianPi n) t =
      t^2 * (∑ i : Fin n, (a i)^2) / 2 := by
  rw [cgf_linear_sum_stdGaussianPi]
  -- Transform ∑ i, (t * a i)^2 / 2 to (∑ i, (t * a i)^2) / 2 to t^2 * (∑ i, (a i)^2) / 2
  rw [← Finset.sum_div]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring
end GaussianMeasure
