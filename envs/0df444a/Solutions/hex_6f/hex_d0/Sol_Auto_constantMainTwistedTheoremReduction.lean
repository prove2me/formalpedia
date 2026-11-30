-- Prove2me | solution 1 for Auto.constantMainTwistedTheoremReduction
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:55:50.097675+00:00
-- url     : https://prove2.me/submissions/28dce3b7-e3c7-4750-be70-14996ebdfd2c

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_3f.hex_bb.Def_LeanNct_Auto_Reduction_AToLambda
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Definitions.hex_3b.hex_3f.Def_LeanNct_Auto_Reduction_FinalReduction
public import Theorems.hex_2e.hex_62.Thm_Auto_aux_constantMainTwistedTheoremReduction_sharp

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution {n : ℕ} (hn : 2 ≤ n) :
    C_mainTwistedTheorem n < (2 : ℝ) ^ 666 := by
  calc
    C_mainTwistedTheorem n < (7 / 8 : ℝ) * (2 : ℝ) ^ 666 :=
      aux_constantMainTwistedTheoremReduction_sharp hn
    _ < (2 : ℝ) ^ 666 := by
      apply mul_lt_of_lt_one_left
      · positivity
      · norm_num
end Auto
