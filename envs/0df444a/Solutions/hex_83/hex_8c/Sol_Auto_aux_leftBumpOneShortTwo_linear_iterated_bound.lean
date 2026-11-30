-- Prove2me | solution 1 for Auto.aux_leftBumpOneShortTwo_linear_iterated_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:42:11.795124+00:00
-- url     : https://prove2.me/submissions/29a97fe8-82c8-4b82-86ab-a7011af82840

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_3f.hex_bb.Def_LeanNct_Auto_Reduction_AToLambda
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Definitions.hex_3b.hex_3f.Def_LeanNct_Auto_Reduction_FinalReduction
public import Theorems.hex_a3.hex_71.Thm_Auto_aux_leftBumpOneShortTwo_linear_deriv
public import Theorems.hex_91.hex_80.Thm_Auto_aux_leftBumpOneShortTwo_linear_deriv_fun
public import Theorems.hex_b5.hex_26.Thm_Auto_aux_leftBumpOneShortTwo_annulus_abs_upper

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution (xi : ℝ)
    (hxi : xi ∈ aux_frequencyAnnulus) (m : ℕ) (hm : m ≤ 2) :
    ‖iteratedDeriv m (fun y : ℝ => 2 * Real.pi * Complex.I * (y : ℂ)) xi‖ ≤ 8 := by
  have habs := aux_leftBumpOneShortTwo_annulus_abs_upper hxi
  interval_cases m
  · rw [iteratedDeriv_zero]
    rw [norm_mul, norm_mul, norm_mul]
    norm_num [Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg Real.pi_pos.le, Complex.norm_I]
    calc
      2 * Real.pi * |xi| ≤ 2 * Real.pi * 1 :=
        mul_le_mul_of_nonneg_left habs (by positivity)
      _ ≤ 2 * 4 * 1 := by
        gcongr
        exact Real.pi_le_four
      _ = 8 := by norm_num
  · rw [iteratedDeriv_one, aux_leftBumpOneShortTwo_linear_deriv]
    rw [norm_mul, norm_mul]
    norm_num [Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg Real.pi_pos.le, Complex.norm_I]
    nlinarith [Real.pi_le_four]
  · rw [show (2 : ℕ) = 1 + 1 by norm_num, iteratedDeriv_succ,
      iteratedDeriv_one, aux_leftBumpOneShortTwo_linear_deriv_fun]
    simp
end Auto
