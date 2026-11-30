-- Prove2me | solution 1 for Auto.aux_reduction_two_bump_constant
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:30:27.092374+00:00
-- url     : https://prove2.me/submissions/e76076f3-1226-41c0-8fa2-a5e6b8ee371f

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
    C_twoBumpEstimate (7 / 6 : ℝ) (7 / 6 : ℝ) < 2 ^ (6 : ℕ) := by
  have hvalue : C_twoBumpEstimate (7 / 6 : ℝ) (7 / 6 : ℝ) =
      (2 : ℝ) ^ (13 / 6 : ℝ) * 7 := by
    norm_num [C_twoBumpEstimate]
  rw [hvalue]
  have hpow : (2 : ℝ) ^ (13 / 6 : ℝ) < (2 : ℝ) ^ (3 : ℝ) :=
    Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)
  norm_num [Real.rpow_natCast] at hpow ⊢
  nlinarith
end Auto
