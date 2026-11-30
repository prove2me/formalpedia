-- Prove2me | solution 1 for Auto.aux_reduction_positive_scale_ratio
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:44:21.611956+00:00
-- url     : https://prove2.me/submissions/ae6f588e-d1a8-4ac0-8b79-4d50b7f35f94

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
theorem _root_.solution (t a : ℝ) (h : ℕ)
    (_ht : 0 ≤ t) (ha : 0 < a) (hta : t ≤ a) :
    t / ((2 : ℝ) ^ h * a) ≤ Real.rpow 2 (-(h : ℝ)) := by
  have hp : 0 < (2 : ℝ) ^ h := pow_pos (by norm_num) _
  calc
    t / ((2 : ℝ) ^ h * a) ≤ a / ((2 : ℝ) ^ h * a) :=
      div_le_div_of_nonneg_right hta (mul_pos hp ha).le
    _ = ((2 : ℝ) ^ h)⁻¹ := by field_simp [ne_of_gt hp, ne_of_gt ha]
    _ = Real.rpow 2 (-(h : ℝ)) := by
      calc
        ((2 : ℝ) ^ h)⁻¹ = (Real.rpow 2 (h : ℝ))⁻¹ := by
          congr 1
          exact (Real.rpow_natCast (2 : ℝ) h).symm
        _ = Real.rpow 2 (-(h : ℝ)) :=
          (Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2) (h : ℝ)).symm
end Auto
