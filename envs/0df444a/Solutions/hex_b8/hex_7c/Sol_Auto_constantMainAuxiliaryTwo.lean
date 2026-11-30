-- Prove2me | solution 1 for Auto.constantMainAuxiliaryTwo
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T02:27:58.764301+00:00
-- url     : https://prove2.me/submissions/2d660f52-1fd8-4143-ae75-aa8e95966893

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_3f.hex_bb.Def_LeanNct_Auto_Reduction_AToLambda
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Definitions.hex_3b.hex_3f.Def_LeanNct_Auto_Reduction_FinalReduction
public import Theorems.hex_98.hex_03.Thm_Auto_constantMainAuxiliaryOne

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution {n : ℕ} (hn : 2 ≤ n) :
    C_mainAuxTwo n < (2 : ℝ) ^ 578 := by
  unfold C_mainAuxTwo
  calc
    24 * C_mainAuxOne n < 24 * (2 : ℝ) ^ 573 :=
      mul_lt_mul_of_pos_left (constantMainAuxiliaryOne hn) (by norm_num)
    _ = 3 * (2 : ℝ) ^ 576 := by
      calc
        24 * (2 : ℝ) ^ 573 = 3 * ((2 : ℝ) ^ 3 * (2 : ℝ) ^ 573) := by
          norm_num
          set_option exponentiation.threshold 1000 in
            ring
        _ = 3 * (2 : ℝ) ^ 576 := by rw [← pow_add]
    _ < 4 * (2 : ℝ) ^ 576 := by
      exact mul_lt_mul_of_pos_right (by norm_num) (by positivity)
    _ = (2 : ℝ) ^ 578 := by
      calc
        4 * (2 : ℝ) ^ 576 = (2 : ℝ) ^ 2 * (2 : ℝ) ^ 576 := by norm_num
        _ = (2 : ℝ) ^ (2 + 576) := by rw [← pow_add]
        _ = (2 : ℝ) ^ 578 := by norm_num
end Auto
