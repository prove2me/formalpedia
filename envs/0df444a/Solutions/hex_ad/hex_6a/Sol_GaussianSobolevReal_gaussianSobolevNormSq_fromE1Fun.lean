-- Prove2me | solution 1 for GaussianSobolevReal.gaussianSobolevNormSq_fromE1Fun
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:51:40.9359+00:00
-- url     : https://prove2.me/submissions/e28ade60-d071-475b-a51a-b644ca725406

import Definitions.hex_0c.hex_b9.Def_SLT_GaussianSobolevDense_Defs
import Definitions.hex_b4.hex_a1.Def_SLT_GaussianSobolevDense_Cutoff
import Definitions.hex_76.hex_d0.Def_SLT_GaussianSobolevDense_Mollification
import Definitions.hex_ba.hex_ab.Def_SLT_GaussianSobolevDense_Density
import Theorems.hex_bd.hex_37.Thm_GaussianSobolevReal_stdGaussianE_1_eq_map_gaussianReal

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Topology GaussianMeasure
open scoped ENNReal NNReal Topology
open GaussianSobolevReal
open MeasureTheory ProbabilityTheory Filter Topology GaussianMeasure
namespace GaussianSobolevReal
theorem _root_.solution (g : GaussianSobolev.E 1 → ℝ) (hg_smooth : ContDiff ℝ 1 g) :
    GaussianSobolevNormSqReal (fromE1Fun g) (gaussianReal 0 1) =
      GaussianSobolev.GaussianSobolevNormSq 1 g (stdGaussianE 1) := by
  have hg_diff := hg_smooth.differentiable one_ne_zero
  unfold GaussianSobolevNormSqReal GaussianSobolev.GaussianSobolevNormSq fromE1Fun
  -- AEMeasurable with the right measure
  have haem : AEMeasurable equivE1Real.symm (gaussianReal 0 1) :=
    measurableEquivE1Real.symm.measurable.aemeasurable
  congr 1
  · -- eLpNorm terms: eLpNorm g (map e.symm γ) = eLpNorm (g ∘ e.symm) γ
    rw [stdGaussianE_1_eq_map_gaussianReal]
    -- Need: AEStronglyMeasurable g (map equivE1Real.symm (gaussianReal 0 1))
    have hg_aesm : AEStronglyMeasurable g (Measure.map equivE1Real.symm (gaussianReal 0 1)) :=
      hg_diff.continuous.aestronglyMeasurable
    rw [eLpNorm_map_measure hg_aesm haem]
  · -- Gradient terms
    rw [stdGaussianE_1_eq_map_gaussianReal]
    -- Need: AEStronglyMeasurable (‖fderiv ℝ g ·‖) (map equivE1Real.symm (gaussianReal 0 1))
    have hfderiv_cont : Continuous (fderiv ℝ g) := hg_smooth.continuous_fderiv one_ne_zero
    have hgrad_aesm : AEStronglyMeasurable (fun x => ‖fderiv ℝ g x‖) (Measure.map equivE1Real.symm (gaussianReal 0 1)) :=
      (continuous_norm.comp hfderiv_cont).aestronglyMeasurable
    rw [eLpNorm_map_measure hgrad_aesm haem]
    -- Need to prove the functions are equal, which makes the eLpNorms equal
    have hfun_eq : (fun x => ‖fderiv ℝ (g ∘ equivE1Real.symm) x‖) =
        (fun x => ‖fderiv ℝ g x‖) ∘ equivE1Real.symm := by
      funext x
      simp only [Function.comp_apply]
      -- Need: ‖fderiv ℝ (g ∘ e.symm) x‖ = ‖fderiv ℝ g (e.symm x)‖
      -- equivE1Real.symm = linearIsometryEquivE1Real.symm as functions
      have heq_symm : ⇑equivE1Real.symm = ⇑linearIsometryEquivE1Real.symm := rfl
      have h : fderiv ℝ (g ∘ equivE1Real.symm) x =
          (fderiv ℝ g (equivE1Real.symm x)).comp (linearIsometryEquivE1Real.symm : ℝ →L[ℝ] GaussianSobolev.E 1) := by
        conv_lhs => rw [heq_symm]
        rw [fderiv_comp x (hg_diff _) linearIsometryEquivE1Real.symm.differentiable.differentiableAt]
        congr 1
        exact linearIsometryEquivE1Real.symm.toContinuousLinearEquiv.fderiv
      rw [h]
      exact ContinuousLinearMap.opNorm_comp_linearIsometryEquiv
        (fderiv ℝ g (equivE1Real.symm x)) linearIsometryEquivE1Real.symm
    rw [hfun_eq]
end GaussianSobolevReal
