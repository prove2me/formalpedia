-- Prove2me | solution 1 for Auto.aux_leftBumpOne_short_two_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:07:22.263036+00:00
-- url     : https://prove2.me/submissions/05786c98-fc75-44e6-8e73-33ebfbe52850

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
theorem _root_.solution (n : ℕ) : 0 ≤ C_leftBumpOneShortTwo n := by
  unfold C_leftBumpOneShortTwo
  exact mul_nonneg (mul_nonneg (mul_nonneg (by positivity)
    (aux_leftBumpOne_whitney_nonneg n))
    (by norm_num [C_thetaTOffcenter])) (sq_nonneg _)
end Auto
