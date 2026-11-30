-- Prove2me | solution 1 for Auto.aux_phiThree.factorA_deriv_zero_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:13:46.211752+00:00
-- url     : https://prove2.me/submissions/6a1ffb88-9a9d-4792-8e58-21c3169f6f1e

module
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Theorems.hex_00.hex_5e.Thm_Auto_aux_phiThree_factorA_contDiff
public import Theorems.hex_f2.hex_06.Thm_Auto_aux_phiThree_factorA_zero
public import Theorems.hex_db.hex_6a.Thm_Auto_aux_phiThree_factorA_deriv_one_le

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter Set
open scoped BigOperators FourierTransform Real ENNReal DomAddAct Convolution
noncomputable section
open Auto.aux_phiThree
namespace Auto.aux_phiThree
theorem _root_.solution (k : ℤ) (x : ℝ) (hx : |x| ≤ 1) :
    ‖iteratedDeriv 0 (factorA k) x‖ ≤ 4 := by
  rw [iteratedDeriv_zero]
  have hdiff : ∀ y ∈ (Set.univ : Set ℝ), DifferentiableAt ℝ (factorA k) y := by
    intro y hy
    exact (factorA_contDiff k 1).differentiable (by norm_num) |>.differentiableAt
  have hderiv : ∀ y ∈ (Set.univ : Set ℝ), ‖deriv (factorA k) y‖ ≤ 4 := by
    intro y hy
    simpa only [iteratedDeriv_succ, iteratedDeriv_zero] using factorA_deriv_one_le k y
  have hmv := (convex_univ : Convex ℝ (Set.univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
    hdiff hderiv (by simp) (by simp) (x := (0 : ℝ)) (y := x)
  calc
    ‖factorA k x‖ = ‖factorA k x - factorA k 0‖ := by rw [factorA_zero]; simp
    _ ≤ 4 * ‖x - 0‖ := hmv
    _ = 4 * |x| := by rw [sub_zero, Real.norm_eq_abs]
    _ ≤ 4 * 1 := mul_le_mul_of_nonneg_left hx (by norm_num)
    _ = 4 := by norm_num
end Auto.aux_phiThree
