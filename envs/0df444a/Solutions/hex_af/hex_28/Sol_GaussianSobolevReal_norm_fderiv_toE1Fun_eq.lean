-- Prove2me | solution 1 for GaussianSobolevReal.norm_fderiv_toE1Fun_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:17:10.944666+00:00
-- url     : https://prove2.me/submissions/63850c74-2ebb-4820-960c-e1ef53964d95

import Definitions.hex_0c.hex_b9.Def_SLT_GaussianSobolevDense_Defs
import Definitions.hex_b4.hex_a1.Def_SLT_GaussianSobolevDense_Cutoff
import Definitions.hex_76.hex_d0.Def_SLT_GaussianSobolevDense_Mollification
import Definitions.hex_ba.hex_ab.Def_SLT_GaussianSobolevDense_Density
import Theorems.hex_8d.hex_79.Thm_GaussianSobolevReal_fderiv_toE1Fun

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Topology GaussianMeasure
open scoped ENNReal NNReal Topology
open GaussianSobolevReal
open MeasureTheory ProbabilityTheory Filter Topology GaussianMeasure
namespace GaussianSobolevReal
theorem _root_.solution (f : ℝ → ℝ) (hf_diff : Differentiable ℝ f) (x : GaussianSobolev.E 1) :
    ‖fderiv ℝ (toE1Fun f) x‖ = ‖fderiv ℝ f (equivE1Real x)‖ := by
  rw [fderiv_toE1Fun f hf_diff x]
  -- The coercion of linearIsometryEquivE1Real to ContinuousLinearMap goes through toLinearIsometry
  have h : (linearIsometryEquivE1Real : GaussianSobolev.E 1 →L[ℝ] ℝ) =
      linearIsometryEquivE1Real.toLinearIsometry.toContinuousLinearMap := rfl
  rw [h]
  exact ContinuousLinearMap.opNorm_comp_linearIsometryEquiv
    (fderiv ℝ f (equivE1Real x)) linearIsometryEquivE1Real
end GaussianSobolevReal
