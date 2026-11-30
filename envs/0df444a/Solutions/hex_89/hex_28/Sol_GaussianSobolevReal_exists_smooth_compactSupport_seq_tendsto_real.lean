-- Prove2me | solution 1 for GaussianSobolevReal.exists_smooth_compactSupport_seq_tendsto_real
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:52:53.852075+00:00
-- url     : https://prove2.me/submissions/2672f87b-6e45-4833-ac65-97f0459907ac

import Definitions.hex_0c.hex_b9.Def_SLT_GaussianSobolevDense_Defs
import Definitions.hex_b4.hex_a1.Def_SLT_GaussianSobolevDense_Cutoff
import Definitions.hex_76.hex_d0.Def_SLT_GaussianSobolevDense_Mollification
import Definitions.hex_ba.hex_ab.Def_SLT_GaussianSobolevDense_Density
import Theorems.hex_61.hex_af.Thm_GaussianSobolev_exists_smooth_compactSupport_seq_tendsto
import Theorems.hex_ca.hex_9c.Thm_GaussianSobolevReal_memW12Gaussian_toE1Fun
import Theorems.hex_af.hex_ee.Thm_GaussianSobolevReal_differentiable_toE1Fun
import Theorems.hex_67.hex_b6.Thm_GaussianSobolevReal_continuous_fderiv_toE1Fun
import Theorems.hex_c6.hex_a8.Thm_GaussianSobolevReal_contDiff_fromE1Fun
import Theorems.hex_cd.hex_09.Thm_GaussianSobolevReal_hasCompactSupport_fromE1Fun
import Theorems.hex_95.hex_65.Thm_GaussianSobolevReal_gaussianSobolevNormSq_sub_eq

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Topology GaussianMeasure
open scoped ENNReal NNReal Topology
open GaussianSobolevReal
open MeasureTheory ProbabilityTheory Filter Topology GaussianMeasure
namespace GaussianSobolevReal
theorem _root_.solution (f : ℝ → ℝ)
    (hf : MemW12GaussianReal f (gaussianReal 0 1))
    (hf_diff : Differentiable ℝ f) (hf_grad_cont : Continuous (fun x => fderiv ℝ f x)) :
    ∃ g : ℕ → (ℝ → ℝ),
      (∀ k, ContDiff ℝ (⊤ : ℕ∞) (g k)) ∧
      (∀ k, HasCompactSupport (g k)) ∧
      Tendsto (fun k => GaussianSobolevNormSqReal (f - g k) (gaussianReal 0 1)) atTop (nhds 0) := by
  -- Transform f to E 1
  let f' := toE1Fun f
  -- Verify hypotheses for the general theorem
  have hf' : GaussianSobolev.MemW12Gaussian 1 f' (stdGaussianE 1) :=
    memW12Gaussian_toE1Fun f hf hf_diff
  have hf'_diff : Differentiable ℝ f' := differentiable_toE1Fun f hf_diff
  have hf'_grad_cont : Continuous (fun x => fderiv ℝ f' x) :=
    continuous_fderiv_toE1Fun f hf_diff hf_grad_cont
  -- Apply the general density theorem
  obtain ⟨g', hg'_smooth, hg'_supp, hg'_conv⟩ :=
    GaussianSobolev.exists_smooth_compactSupport_seq_tendsto f' hf' hf'_diff hf'_grad_cont
  -- Transform the sequence back to ℝ
  use fun k => fromE1Fun (g' k)
  refine ⟨?_, ?_, ?_⟩
  · -- Smoothness
    intro k
    exact contDiff_fromE1Fun (g' k) (hg'_smooth k)
  · -- Compact support
    intro k
    exact hasCompactSupport_fromE1Fun (g' k) (hg'_supp k)
  · -- Convergence
    -- The key is: ‖f - fromE1Fun (g' k)‖ = ‖toE1Fun f - g' k‖
    have heq : (fun k => GaussianSobolevNormSqReal (f - fromE1Fun (g' k)) (gaussianReal 0 1)) =
        fun k => GaussianSobolev.GaussianSobolevNormSq 1 (f' - g' k) (stdGaussianE 1) := by
      ext k
      rw [gaussianSobolevNormSq_sub_eq f (g' k) hf_diff hf_grad_cont]
      -- g' k is ContDiff ⊤, hence ContDiff 1
      exact (hg'_smooth k).of_le (WithTop.coe_le_coe.mpr le_top)
    rw [heq]
    exact hg'_conv
end GaussianSobolevReal
