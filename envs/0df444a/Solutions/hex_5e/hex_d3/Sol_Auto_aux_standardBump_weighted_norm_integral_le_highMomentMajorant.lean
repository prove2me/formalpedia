-- Prove2me | solution 1 for Auto.aux_standardBump_weighted_norm_integral_le_highMomentMajorant
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:11:05.281775+00:00
-- url     : https://prove2.me/submissions/6bd85b3f-72b3-4736-a9c9-59e426f87d25

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_d9.hex_57.Thm_Auto_aux_standardBump_weighted_norm_integrable
public import Theorems.hex_a3.hex_09.Thm_Auto_aux_standardBump_weighted_abs_le_highMomentMajorant

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution (N : ℕ) :
    ∫ x : ℝ, |x| ^ N * ‖(standardBump x : ℂ)‖ ≤
      (3 * (2 : ℝ) ^ (N * (N + 1) / 2 + 2 * (N + 1))) * Real.pi := by
  let A : ℝ := 3 * (2 : ℝ) ^ (N * (N + 1) / 2 + 2 * (N + 1))
  have hweight : Integrable (fun x : ℝ => |x| ^ N * ‖(standardBump x : ℂ)‖) :=
    aux_standardBump_weighted_norm_integrable N
  have hmajorant : Integrable (fun x : ℝ => A * (1 + x ^ 2)⁻¹) :=
    integrable_inv_one_add_sq.const_mul A
  calc
    ∫ x : ℝ, |x| ^ N * ‖(standardBump x : ℂ)‖ ≤
        ∫ x : ℝ, A * (1 + x ^ 2)⁻¹ := by
          apply integral_mono hweight hmajorant
          intro x
          change |x| ^ N * ‖(standardBump x : ℂ)‖ ≤ A * (1 + x ^ 2)⁻¹
          rw [Complex.norm_real, Real.norm_eq_abs]
          exact aux_standardBump_weighted_abs_le_highMomentMajorant N x
    _ = A * Real.pi := by rw [integral_const_mul, integral_univ_inv_one_add_sq]
end Auto
