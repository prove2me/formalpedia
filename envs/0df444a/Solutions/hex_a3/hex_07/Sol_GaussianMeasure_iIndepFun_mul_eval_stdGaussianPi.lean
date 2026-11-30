-- Prove2me | solution 1 for GaussianMeasure.iIndepFun_mul_eval_stdGaussianPi
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:30:51.508338+00:00
-- url     : https://prove2.me/submissions/c80ca4f0-bad4-46fa-a4a5-02227c0c610d

import Definitions.hex_12.hex_50.Def_SLT_MeasureInfrastructure
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.Basic
import Definitions.hex_93.hex_04.Def_SLT_GaussianMeasure
import Theorems.hex_18.hex_9b.Thm_GaussianMeasure_iIndepFun_eval_stdGaussianPi

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Finset BigOperators
open GaussianMeasure
variable {n : ℕ}
namespace GaussianMeasure
theorem _root_.solution (a : Fin n → ℝ) :
    iIndepFun (fun i (w : Fin n → ℝ) => a i * w i) (stdGaussianPi n) := by
  apply iIndepFun.comp iIndepFun_eval_stdGaussianPi
  intro i
  exact measurable_const_mul (a i)
end GaussianMeasure
