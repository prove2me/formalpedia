-- Prove2me | solution 1 for Auto.constantMainAuxiliaryOne
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:25:28.177862+00:00
-- url     : https://prove2.me/submissions/f641a9e6-d874-42d9-b99b-a8f78c045ad1

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_3f.hex_bb.Def_LeanNct_Auto_Reduction_AToLambda
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Definitions.hex_3b.hex_3f.Def_LeanNct_Auto_Reduction_FinalReduction
public import Theorems.hex_45.hex_6b.Thm_Auto_aux_constantMainAuxOne_sharp

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution {n : ℕ} (hn : 2 ≤ n) :
    C_mainAuxOne n < (2 : ℝ) ^ 573 := by
  calc
    C_mainAuxOne n < (1397 / 2048 : ℝ) * (2 : ℝ) ^ 573 :=
      aux_constantMainAuxOne_sharp hn
    _ < (2 : ℝ) ^ 573 := by
      apply mul_lt_of_lt_one_left
      · positivity
      · norm_num
end Auto
