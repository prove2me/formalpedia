-- Prove2me | solution 1 for GaussianSobolev.fderiv_mollify_eq_mollify_fderiv_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:45:11.029269+00:00
-- url     : https://prove2.me/submissions/5ec0c1ef-6a8a-4ae6-bad4-8dc11f0120b9

import Definitions.hex_0c.hex_b9.Def_SLT_GaussianSobolevDense_Defs
import Definitions.hex_b4.hex_a1.Def_SLT_GaussianSobolevDense_Cutoff
import Mathlib.Analysis.Convolution
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Definitions.hex_76.hex_d0.Def_SLT_GaussianSobolevDense_Mollification
import Theorems.hex_98.hex_c0.Thm_GaussianSobolev_mollify_eq_convolution
import Theorems.hex_97.hex_39.Thm_GaussianSobolev_stdMollifierPi_contDiff


set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Topology GaussianMeasure
open scoped ENNReal NNReal Topology Convolution Pointwise
open GaussianSobolev
variable {n : ℕ}
namespace GaussianSobolev
theorem _root_.solution {g : E n → ℝ} {ε : ℝ} (hε : 0 < ε)
    (hg_c1 : ContDiff ℝ 1 g) (hg_supp : HasCompactSupport g) (x : E n) (v : E n) :
    fderiv ℝ (mollify ε g) x v = mollify ε (fun y => fderiv ℝ g y v) x := by
  rw [mollify_eq_convolution g]
  have hρ_int : LocallyIntegrable (stdMollifierPi n ε) volume :=
    (stdMollifierPi_contDiff hε).continuous.locallyIntegrable
  have h_fderiv := HasCompactSupport.hasFDerivAt_convolution_left mulLR hg_supp hg_c1 hρ_int x
  rw [HasFDerivAt.fderiv h_fderiv]
  simp only [mollify, convolution]
  have h_eq : ∀ t, (((ContinuousLinearMap.precompL (E n) mulLR) (fderiv ℝ g t))
      (stdMollifierPi n ε (x - t))) v = (fderiv ℝ g t v) * (stdMollifierPi n ε (x - t)) := by
    intro t
    rw [ContinuousLinearMap.precompL_apply, mulLR, ContinuousLinearMap.mul_apply']
  have hfderiv_supp : HasCompactSupport (fderiv ℝ g) := hg_supp.fderiv ℝ
  have hfderiv_cont : Continuous (fderiv ℝ g) := hg_c1.continuous_fderiv one_ne_zero
  have h_conv_exists : ConvolutionExistsAt (fderiv ℝ g) (stdMollifierPi n ε) x
      (ContinuousLinearMap.precompL (E n) mulLR) volume :=
    hfderiv_supp.convolutionExists_left (ContinuousLinearMap.precompL (E n) mulLR)
      hfderiv_cont hρ_int x
  have h_convex : MeasureTheory.Integrable
      (fun t => ((ContinuousLinearMap.precompL (E n) mulLR) (fderiv ℝ g t))
        (stdMollifierPi n ε (x - t))) volume := h_conv_exists.integrable
  rw [ContinuousLinearMap.integral_apply h_convex v]
  simp_rw [h_eq]
  rw [← MeasureTheory.integral_sub_left_eq_self
      (fun t => (fderiv ℝ g t) v * stdMollifierPi n ε (x - t)) volume x]
  congr 1
  ext y
  simp only [sub_sub_cancel]
end GaussianSobolev
