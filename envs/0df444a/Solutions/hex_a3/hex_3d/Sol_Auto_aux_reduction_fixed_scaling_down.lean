-- Prove2me | solution 1 for Auto.aux_reduction_fixed_scaling_down
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:21:01.8798+00:00
-- url     : https://prove2.me/submissions/ad9a63f0-4a94-4069-b115-51323042fff7

module
public import Definitions.hex_0e.hex_bb.Def_LeanNct_Auto_MainArgument_MainInduction
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
public import Theorems.hex_17.hex_7c.Thm_Auto_aux_scaledBracketBumpReal_le_of_abs_le_mul
public import Theorems.hex_4c.hex_88.Thm_Auto_aux_scaledBracketBumpReal_nonneg


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution (s x : ℝ) (hs : 0 < s) :
    scaledBracketBumpReal (7 / 6 : ℝ) s (x / Real.sqrt 2) ≤
      2 * scaledBracketBumpReal (7 / 6 : ℝ) s x := by
  have hsqrt : 0 < Real.sqrt (2 : ℝ) := Real.sqrt_pos.2 (by norm_num)
  have hinv : (Real.sqrt (2 : ℝ))⁻¹ ≤ Real.sqrt 2 := by
    apply (inv_le_iff_one_le_mul₀ hsqrt).mpr
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have habs : |x| ≤ Real.sqrt 2 * |x / Real.sqrt 2| := by
    rw [abs_div, abs_of_pos hsqrt]
    field_simp
    exact le_rfl
  have hcomp := aux_scaledBracketBumpReal_le_of_abs_le_mul (7 / 6 : ℝ)
    (by norm_num) hs hsqrt le_rfl hinv habs
  have hfactor : Real.rpow (Real.sqrt 2) (7 / 6 : ℝ) ≤ 2 := by
    calc
      Real.rpow (Real.sqrt 2) (7 / 6 : ℝ) =
          Real.rpow 2 ((1 / 2 : ℝ) * (7 / 6 : ℝ)) := by
        rw [Real.sqrt_eq_rpow]
        exact (Real.rpow_mul (by norm_num : 0 ≤ (2 : ℝ))
          (1 / 2 : ℝ) (7 / 6 : ℝ)).symm
      _ ≤ Real.rpow 2 (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = 2 := by norm_num
  calc
    scaledBracketBumpReal (7 / 6 : ℝ) s (x / Real.sqrt 2) ≤
        Real.rpow (Real.sqrt 2) (7 / 6 : ℝ) *
          scaledBracketBumpReal (7 / 6 : ℝ) s x := hcomp
    _ ≤ 2 * scaledBracketBumpReal (7 / 6 : ℝ) s x :=
      mul_le_mul_of_nonneg_right hfactor
        (aux_scaledBracketBumpReal_nonneg _ _ _ hs)
end Auto
