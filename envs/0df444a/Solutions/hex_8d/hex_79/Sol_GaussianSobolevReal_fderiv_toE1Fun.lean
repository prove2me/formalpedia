-- Prove2me | solution 1 for GaussianSobolevReal.fderiv_toE1Fun
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:18:42.998281+00:00
-- url     : https://prove2.me/submissions/917242fd-7771-4a9d-8aac-f60af3beb1a7

import Definitions.hex_0c.hex_b9.Def_SLT_GaussianSobolevDense_Defs
import Definitions.hex_b4.hex_a1.Def_SLT_GaussianSobolevDense_Cutoff
import Definitions.hex_76.hex_d0.Def_SLT_GaussianSobolevDense_Mollification
import Definitions.hex_ba.hex_ab.Def_SLT_GaussianSobolevDense_Density

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Topology GaussianMeasure
open scoped ENNReal NNReal Topology
open GaussianSobolevReal
open MeasureTheory ProbabilityTheory Filter Topology GaussianMeasure
namespace GaussianSobolevReal
theorem _root_.solution (f : ℝ → ℝ) (hf_diff : Differentiable ℝ f) (x : GaussianSobolev.E 1) :
    fderiv ℝ (toE1Fun f) x = (fderiv ℝ f (equivE1Real x)).comp (linearIsometryEquivE1Real : GaussianSobolev.E 1 →L[ℝ] ℝ) := by
  unfold toE1Fun
  have hdiff_eq : DifferentiableAt ℝ equivE1Real x := linearIsometryEquivE1Real.differentiable.differentiableAt
  rw [fderiv_comp x (hf_diff (equivE1Real x)) hdiff_eq]
  congr 1
  -- fderiv of a linear isometry equiv is itself
  exact linearIsometryEquivE1Real.toContinuousLinearEquiv.fderiv
end GaussianSobolevReal
