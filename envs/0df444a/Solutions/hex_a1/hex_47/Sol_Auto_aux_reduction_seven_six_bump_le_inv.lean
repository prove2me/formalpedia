-- Prove2me | solution 1 for Auto.aux_reduction_seven_six_bump_le_inv
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:30:36.675164+00:00
-- url     : https://prove2.me/submissions/929f1309-28b6-42a8-945d-b70770a6c034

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
theorem _root_.solution (s x : ℝ) (hs : 0 < s) :
    scaledBracketBumpReal (7 / 6 : ℝ) s x ≤ s⁻¹ := by
  unfold scaledBracketBumpReal
  have hbase : 1 ≤ 1 + |s⁻¹ * x| := by linarith [abs_nonneg (s⁻¹ * x)]
  have hpow : Real.rpow (1 + |s⁻¹ * x|) (-(7 / 6 : ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hbase (by norm_num)
  calc
    s⁻¹ * Real.rpow (1 + |s⁻¹ * x|) (-(7 / 6 : ℝ)) ≤ s⁻¹ * 1 :=
      mul_le_mul_of_nonneg_left hpow (inv_nonneg.mpr hs.le)
    _ = s⁻¹ := by ring
end Auto
