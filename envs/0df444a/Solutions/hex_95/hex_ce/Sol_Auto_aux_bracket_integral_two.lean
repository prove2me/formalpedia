-- Prove2me | solution 1 for Auto.aux_bracket_integral_two
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:08:02.614699+00:00
-- url     : https://prove2.me/submissions/8609ab9a-006f-41cc-a28d-33596fc31aab

module
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Theorems.hex_84.hex_21.Thm_Auto_aux_twoBump_baseIntegral


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal FourierTransform Real Convolution RealInnerProductSpace
noncomputable section
namespace Auto
theorem _root_.solution :
    (∫ x : ℝ, bracketBump x ^ 2) = 2 := by
  calc
    (∫ x : ℝ, bracketBump x ^ 2) =
        ∫ x : ℝ, (1 + |x|) ^ (-(2 : ℝ)) := by
      congr 1
      funext x
      rw [bracketBump, inv_pow]
      rw [Real.rpow_neg (by positivity)]
      congr 1
      exact (Real.rpow_natCast (1 + |x|) 2).symm
    _ = 2 := by
      rw [aux_twoBump_baseIntegral 2 (by norm_num)]
      norm_num
end Auto
