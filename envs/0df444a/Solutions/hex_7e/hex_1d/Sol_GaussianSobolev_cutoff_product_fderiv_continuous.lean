-- Prove2me | solution 1 for GaussianSobolev.cutoff_product_fderiv_continuous
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:20:10.265549+00:00
-- url     : https://prove2.me/submissions/14cf6f94-2acb-4038-8bc8-342d0abf7f73

import Definitions.hex_0c.hex_b9.Def_SLT_GaussianSobolevDense_Defs
import Definitions.hex_b4.hex_a1.Def_SLT_GaussianSobolevDense_Cutoff
import Mathlib.Analysis.Convolution
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Definitions.hex_76.hex_d0.Def_SLT_GaussianSobolevDense_Mollification
import Theorems.hex_47.hex_cd.Thm_GaussianSobolev_smoothCutoffR_contDiff


set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Topology GaussianMeasure
open scoped ENNReal NNReal Topology Convolution Pointwise
open GaussianSobolev
variable {n : ℕ}
namespace GaussianSobolev
theorem _root_.solution {f : E n → ℝ} {R : ℝ} (hR : 0 < R)
    (hf_diff : Differentiable ℝ f)
    (hf_grad_cont : Continuous (fun x => fderiv ℝ f x)) :
    Continuous (fun x => fderiv ℝ (f * smoothCutoffR R) x) := by
  have hχ_diff := (@smoothCutoffR_contDiff n R hR).differentiable (WithTop.coe_ne_zero.mpr ENat.top_ne_zero)
  have hχ_cont : Continuous (fun x => smoothCutoffR R x) := (@smoothCutoffR_contDiff n R hR).continuous
  have hχ_fderiv_cont : Continuous (fun x => fderiv ℝ (smoothCutoffR R) x) :=
    (@smoothCutoffR_contDiff n R hR).continuous_fderiv (WithTop.coe_ne_zero.mpr ENat.top_ne_zero)
  have h_eq : ∀ x, fderiv ℝ (f * smoothCutoffR R) x =
      (smoothCutoffR R x) • (fderiv ℝ f x) + (f x) • (fderiv ℝ (smoothCutoffR R) x) := by
    intro x
    ext v
    simp only [add_apply, smul_apply]
    rw [fderiv_mul (hf_diff x) (hχ_diff x)]
    simp only [add_apply, smul_apply, smul_eq_mul]
    ring
  simp_rw [h_eq]
  apply Continuous.add
  · apply Continuous.smul hχ_cont hf_grad_cont
  · apply Continuous.smul hf_diff.continuous hχ_fderiv_cont
end GaussianSobolev
