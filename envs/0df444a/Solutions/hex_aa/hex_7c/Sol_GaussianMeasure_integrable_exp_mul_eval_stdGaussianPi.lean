-- Prove2me | solution 1 for GaussianMeasure.integrable_exp_mul_eval_stdGaussianPi
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:06:11.557687+00:00
-- url     : https://prove2.me/submissions/3c86a878-617e-4d36-b401-27bdb5437191

import Definitions.hex_12.hex_50.Def_SLT_MeasureInfrastructure
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.Basic
import Definitions.hex_93.hex_04.Def_SLT_GaussianMeasure
import Theorems.hex_34.hex_c6.Thm_GaussianMeasure_mgf_eval_stdGaussianPi

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Finset BigOperators
open GaussianMeasure
variable {n : ℕ}
namespace GaussianMeasure
theorem _root_.solution (i : Fin n) (t : ℝ) :
    Integrable (fun w : Fin n → ℝ => exp (t * w i)) (stdGaussianPi n) := by
  -- Use mgf_pos_iff: 0 < mgf X μ t ↔ Integrable (fun ω => exp (t * X ω)) μ
  -- Since mgf = exp(t²/2) > 0, we have integrability
  have h_mgf : mgf (fun w : Fin n → ℝ => w i) (stdGaussianPi n) t = exp (t^2 / 2) :=
    mgf_eval_stdGaussianPi i t
  have h_pos : 0 < mgf (fun w : Fin n → ℝ => w i) (stdGaussianPi n) t := by
    rw [h_mgf]; exact exp_pos _
  exact mgf_pos_iff.mp h_pos
end GaussianMeasure
