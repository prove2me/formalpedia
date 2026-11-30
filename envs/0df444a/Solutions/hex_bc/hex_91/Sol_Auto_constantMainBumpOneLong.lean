-- Prove2me | solution 1 for Auto.constantMainBumpOneLong
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:29:20.874697+00:00
-- url     : https://prove2.me/submissions/6bb07d43-091b-4b96-a9e4-720024cc9a45

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_3f.hex_bb.Def_LeanNct_Auto_Reduction_AToLambda
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Definitions.hex_3b.hex_3f.Def_LeanNct_Auto_Reduction_FinalReduction
public import Theorems.hex_e6.hex_33.Thm_Auto_constantMainBumpOneLongTwo
public import Theorems.hex_70.hex_54.Thm_Auto_aux_mainBumpOneLong_one_sharp

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution {n : ℕ} (hn : 2 ≤ n) :
    C_mainBumpOneLong n < (11 / 16 : ℝ) * (2 : ℝ) ^ 606 := by
  have h1 := aux_mainBumpOneLong_one_sharp hn
  have h2 := constantMainBumpOneLongTwo hn
  have h605 : (2 : ℝ) ^ 605 = (2 : ℝ) ^ 62 * (2 : ℝ) ^ 543 := by
    rw [← pow_add]
  have h606 : (2 : ℝ) ^ 606 = (2 : ℝ) ^ 63 * (2 : ℝ) ^ 543 := by
    rw [← pow_add]
  have h63 : (2 : ℝ) ^ 63 = 2 * (2 : ℝ) ^ 62 := by
    rw [show 63 = 1 + 62 by norm_num, pow_add]
    norm_num
  have hcore : (1397 / 2048 : ℝ) * (2 : ℝ) ^ 63 + 16 / 9 <
      (11 / 16 : ℝ) * (2 : ℝ) ^ 63 := by
    set_option exponentiation.threshold 1000 in
      norm_num
  unfold C_mainBumpOneLong
  calc
    2 * (C_mainBumpOneLongOne n + C_mainBumpOneLongTwo n) <
        2 * ((1397 / 2048 : ℝ) * (2 : ℝ) ^ 605 +
          (8 / 9 : ℝ) * (2 : ℝ) ^ 543) :=
      mul_lt_mul_of_pos_left (add_lt_add h1 h2) (by norm_num)
    _ = ((1397 / 2048 : ℝ) * (2 : ℝ) ^ 63 + 16 / 9) * (2 : ℝ) ^ 543 := by
      rw [h605, h63]
      set_option exponentiation.threshold 1000 in
        ring
    _ < ((11 / 16 : ℝ) * (2 : ℝ) ^ 63) * (2 : ℝ) ^ 543 :=
      mul_lt_mul_of_pos_right hcore (by positivity)
    _ = (11 / 16 : ℝ) * (2 : ℝ) ^ 606 := by
      rw [h606]
      set_option exponentiation.threshold 1000 in
        ring
end Auto
