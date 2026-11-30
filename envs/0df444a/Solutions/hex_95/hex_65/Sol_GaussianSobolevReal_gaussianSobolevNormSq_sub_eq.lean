-- Prove2me | solution 1 for GaussianSobolevReal.gaussianSobolevNormSq_sub_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:52:17.176973+00:00
-- url     : https://prove2.me/submissions/c70dc8d5-47e4-4eb1-979b-cc33807eb6d1

import Definitions.hex_0c.hex_b9.Def_SLT_GaussianSobolevDense_Defs
import Definitions.hex_b4.hex_a1.Def_SLT_GaussianSobolevDense_Cutoff
import Definitions.hex_76.hex_d0.Def_SLT_GaussianSobolevDense_Mollification
import Definitions.hex_ba.hex_ab.Def_SLT_GaussianSobolevDense_Density
import Theorems.hex_ad.hex_6a.Thm_GaussianSobolevReal_gaussianSobolevNormSq_fromE1Fun
import Theorems.hex_c4.hex_4e.Thm_GaussianSobolevReal_fromE1Fun_toE1Fun
import Theorems.hex_fb.hex_31.Thm_GaussianSobolevReal_fromE1Fun_sub

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Topology GaussianMeasure
open scoped ENNReal NNReal Topology
open GaussianSobolevReal
open MeasureTheory ProbabilityTheory Filter Topology GaussianMeasure
namespace GaussianSobolevReal
theorem _root_.solution (f : ℝ → ℝ) (g : GaussianSobolev.E 1 → ℝ)
    (hf_diff : Differentiable ℝ f) (hf_grad_cont : Continuous (fderiv ℝ f))
    (hg_smooth : ContDiff ℝ 1 g) :
    GaussianSobolevNormSqReal (f - fromE1Fun g) (gaussianReal 0 1) =
      GaussianSobolev.GaussianSobolevNormSq 1 (toE1Fun f - g) (stdGaussianE 1) := by
  have h1 : f - fromE1Fun g = fromE1Fun (toE1Fun f - g) := by
    rw [fromE1Fun_sub, fromE1Fun_toE1Fun]
  rw [h1]
  apply gaussianSobolevNormSq_fromE1Fun
  -- toE1Fun f - g is ContDiff 1 since toE1Fun f is smooth (f is ContDiff 1) and g is
  have hf_contdiff : ContDiff ℝ 1 f := contDiff_one_iff_fderiv.mpr ⟨hf_diff, hf_grad_cont⟩
  have hf'_smooth : ContDiff ℝ 1 (toE1Fun f) := by
    unfold toE1Fun
    exact hf_contdiff.comp linearIsometryEquivE1Real.contDiff
  exact hf'_smooth.sub hg_smooth
end GaussianSobolevReal
