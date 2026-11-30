-- Prove2me | solution 1 for Auto.aux_reduction_hzero_orthogonal_constant
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:48:48.567125+00:00
-- url     : https://prove2.me/submissions/f7fb3982-dff8-4836-957b-4a1d5bacfce3

module
public import Definitions.hex_0e.hex_bb.Def_LeanNct_Auto_MainArgument_MainInduction
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution :
    max (Real.rpow (2 * Real.sqrt 2) (7 / 6 : ℝ))
      (Real.rpow (2 * Real.sqrt 2) (7 / 6 : ℝ)) ≤ 4 := by
  rw [max_self]
  have hA : 2 * Real.sqrt 2 = Real.rpow 2 (3 / 2 : ℝ) := by
    calc
      2 * Real.sqrt 2 = 2 * Real.rpow 2 (1 / 2 : ℝ) := by
        change 2 * Real.sqrt 2 = 2 * ((2 : ℝ) ^ (1 / (2 : ℝ)))
        rw [Real.sqrt_eq_rpow]
      _ = Real.rpow 2 (1 : ℝ) * Real.rpow 2 (1 / 2 : ℝ) := by norm_num
      _ = Real.rpow 2 ((1 : ℝ) + 1 / 2) :=
        (Real.rpow_add (by norm_num : 0 < (2 : ℝ)) _ _).symm
      _ = Real.rpow 2 (3 / 2 : ℝ) := by congr 1; ring
  apply le_of_lt
  calc
    Real.rpow (2 * Real.sqrt 2) (7 / 6 : ℝ) =
        Real.rpow 2 ((3 / 2 : ℝ) * (7 / 6 : ℝ)) := by
      rw [hA]
      exact (Real.rpow_mul (by norm_num : 0 ≤ (2 : ℝ))
        (3 / 2 : ℝ) (7 / 6 : ℝ)).symm
    _ = Real.rpow 2 (7 / 4 : ℝ) := by congr 1; ring
    _ < Real.rpow 2 (2 : ℝ) :=
      Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)
    _ = 4 := by norm_num
end Auto
