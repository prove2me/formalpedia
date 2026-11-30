-- Prove2me | solution 1 for Auto.aux_leftBumpOne_short_one_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:07:21.455903+00:00
-- url     : https://prove2.me/submissions/2e63e971-4aad-4266-9aa8-4e6089e5626d

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_3f.hex_bb.Def_LeanNct_Auto_Reduction_AToLambda
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Definitions.hex_3b.hex_3f.Def_LeanNct_Auto_Reduction_FinalReduction
public import Theorems.hex_44.hex_99.Thm_Auto_aux_leftBumpOne_whitney_nonneg

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution (n : ℕ) : 0 ≤ C_leftBumpOneShortOne n := by
  unfold C_leftBumpOneShortOne
  exact mul_nonneg (mul_nonneg (mul_nonneg (by positivity)
    (aux_leftBumpOne_whitney_nonneg n)) (sq_nonneg _))
    (by norm_num [C_thetaTOffcenter])
end Auto
