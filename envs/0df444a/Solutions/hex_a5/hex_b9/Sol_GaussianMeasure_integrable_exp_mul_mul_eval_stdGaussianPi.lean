-- Prove2me | solution 1 for GaussianMeasure.integrable_exp_mul_mul_eval_stdGaussianPi
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:06:51.754963+00:00
-- url     : https://prove2.me/submissions/c7a5b263-4ce8-40e3-aefe-e6320dd3f6fd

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
theorem _root_.solution (a : ℝ) (i : Fin n) (t : ℝ) :
    Integrable (fun w : Fin n → ℝ => exp (t * (a * w i))) (stdGaussianPi n) := by
  have h_eq : (fun w : Fin n → ℝ => exp (t * (a * w i))) =
      (fun w => exp ((t * a) * w i)) := by ext w; ring_nf
  rw [h_eq]
  exact integrable_exp_mul_eval_stdGaussianPi i (t * a)
end GaussianMeasure
