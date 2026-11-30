-- Prove2me | solution 1 for GaussianSobolev.gaussianSobolevNormSq_add_le_of_diff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:45:15.932459+00:00
-- url     : https://prove2.me/submissions/7d629ea7-ad67-43f4-91f5-e9744e3eba4e

import Definitions.hex_0c.hex_b9.Def_SLT_GaussianSobolevDense_Defs
import Definitions.hex_b4.hex_a1.Def_SLT_GaussianSobolevDense_Cutoff
import Definitions.hex_76.hex_d0.Def_SLT_GaussianSobolevDense_Mollification
import Definitions.hex_ba.hex_ab.Def_SLT_GaussianSobolevDense_Density
import Theorems.hex_f2.hex_11.Thm_GaussianSobolev_ennreal_sq_add_le
import Theorems.hex_fa.hex_86.Thm_P2M_GaussianSobolev_eLpNorm_add_sq_le__480a557dc46c

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Topology GaussianMeasure
open scoped ENNReal NNReal Topology
open GaussianSobolev
variable {n : ℕ}
namespace GaussianSobolev
theorem _root_.solution (f g : E n → ℝ) (γ : Measure (E n))
    (hf : AEStronglyMeasurable f γ) (hg : AEStronglyMeasurable g γ)
    (hf_diff : Differentiable ℝ f) (hg_diff : Differentiable ℝ g)
    (hf_cont : Continuous (fun x => fderiv ℝ f x))
    (hg_cont : Continuous (fun x => fderiv ℝ g x)) :
    GaussianSobolevNormSq n (f + g) γ ≤
      2 * GaussianSobolevNormSq n f γ + 2 * GaussianSobolevNormSq n g γ := by
  simp only [GaussianSobolevNormSq]
  -- L² term uses the triangle inequality
  have hL2 := eLpNorm_add_sq_le' f g γ hf hg
  -- Gradient term: use that fderiv (f + g) = fderiv f + fderiv g for differentiable functions
  have hgrad_eq : ∀ x, fderiv ℝ (f + g) x = fderiv ℝ f x + fderiv ℝ g x := by
    intro x
    exact fderiv_add (hf_diff x) (hg_diff x)
  -- Therefore ||fderiv (f+g) x|| ≤ ||fderiv f x|| + ||fderiv g x||
  have hgrad_bound : ∀ x, ‖fderiv ℝ (f + g) x‖ ≤ ‖fderiv ℝ f x‖ + ‖fderiv ℝ g x‖ := by
    intro x
    rw [hgrad_eq]
    exact norm_add_le _ _
  -- Measurability of gradient norms
  have hf_norm_aesm : AEStronglyMeasurable (fun x => ‖fderiv ℝ f x‖) γ :=
    hf_cont.aestronglyMeasurable.norm
  have hg_norm_aesm : AEStronglyMeasurable (fun x => ‖fderiv ℝ g x‖) γ :=
    hg_cont.aestronglyMeasurable.norm
  -- Use monotonicity: ||grad(f+g)||_Lp ≤ ||grad f + grad g||_Lp
  have hmono : eLpNorm (fun x => ‖fderiv ℝ (f + g) x‖) 2 γ ≤
      eLpNorm (fun x => ‖fderiv ℝ f x‖ + ‖fderiv ℝ g x‖) 2 γ := by
    apply eLpNorm_mono_real
    intro x
    simp only [Real.norm_eq_abs, abs_norm]
    exact hgrad_bound x
  -- Triangle inequality for gradient L² norms
  have h2 : (1 : ℝ≥0∞) ≤ 2 := by norm_num
  have hgrad_tri := eLpNorm_add_le hf_norm_aesm hg_norm_aesm h2
  -- Combine bounds for gradient term
  have hgrad : eLpNorm (fun x => ‖fderiv ℝ (f + g) x‖) 2 γ ^ 2 ≤
      2 * eLpNorm (fun x => ‖fderiv ℝ f x‖) 2 γ ^ 2 +
      2 * eLpNorm (fun x => ‖fderiv ℝ g x‖) 2 γ ^ 2 := by
    calc eLpNorm (fun x => ‖fderiv ℝ (f + g) x‖) 2 γ ^ 2
        ≤ eLpNorm (fun x => ‖fderiv ℝ f x‖ + ‖fderiv ℝ g x‖) 2 γ ^ 2 :=
          ENNReal.pow_le_pow_left hmono
      _ ≤ (eLpNorm (fun x => ‖fderiv ℝ f x‖) 2 γ + eLpNorm (fun x => ‖fderiv ℝ g x‖) 2 γ)^2 :=
          ENNReal.pow_le_pow_left hgrad_tri
      _ ≤ 2 * eLpNorm (fun x => ‖fderiv ℝ f x‖) 2 γ ^ 2 +
          2 * eLpNorm (fun x => ‖fderiv ℝ g x‖) 2 γ ^ 2 := ennreal_sq_add_le _ _
  -- Combine L² and gradient bounds
  calc eLpNorm (f + g) 2 γ ^ 2 + eLpNorm (fun x => ‖fderiv ℝ (f + g) x‖) 2 γ ^ 2
      ≤ (2 * eLpNorm f 2 γ ^ 2 + 2 * eLpNorm g 2 γ ^ 2) +
        (2 * eLpNorm (fun x => ‖fderiv ℝ f x‖) 2 γ ^ 2 +
         2 * eLpNorm (fun x => ‖fderiv ℝ g x‖) 2 γ ^ 2) := add_le_add hL2 hgrad
    _ = 2 * (eLpNorm f 2 γ ^ 2 + eLpNorm (fun x => ‖fderiv ℝ f x‖) 2 γ ^ 2) +
        2 * (eLpNorm g 2 γ ^ 2 + eLpNorm (fun x => ‖fderiv ℝ g x‖) 2 γ ^ 2) := by ring
end GaussianSobolev
