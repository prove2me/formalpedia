-- Prove2me | solution 1 for Auto.aux_mainBumpOne_C_long_pos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:06:13.282134+00:00
-- url     : https://prove2.me/submissions/b95fe754-ee50-4593-8cd5-0b7ddc698279

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_3f.hex_bb.Def_LeanNct_Auto_Reduction_AToLambda
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Definitions.hex_3b.hex_3f.Def_LeanNct_Auto_Reduction_FinalReduction
public import Theorems.hex_de.hex_39.Thm_Auto_aux_mainBumpOneLong_two_nonneg
public import Theorems.hex_ea.hex_cb.Thm_Auto_aux_mainBumpOne_C_mainAuxOne_pos

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution (n : ℕ) :
    0 < C_mainBumpOneLong n := by
  have hOne : 0 < C_mainBumpOneLongOne n := by
    unfold C_mainBumpOneLongOne
    exact mul_pos (sq_pos_of_pos (by norm_num [C_uniPair]))
      (aux_mainBumpOne_C_mainAuxOne_pos n)
  unfold C_mainBumpOneLong
  exact mul_pos (by norm_num) (add_pos_of_pos_of_nonneg hOne
    (aux_mainBumpOneLong_two_nonneg n))
end Auto
