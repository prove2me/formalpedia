-- Prove2me | solution 1 for Auto.constantMainBumpOneLongOne
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T02:27:54.060867+00:00
-- url     : https://prove2.me/submissions/84d3f08a-c084-4c34-beed-d6f66c35fdcb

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
    C_mainBumpOneLongOne n < (2 : ℝ) ^ 605 := by
  unfold C_mainBumpOneLongOne
  calc
    (2 * C_uniPair) ^ 2 * C_mainAuxOne n <
        (2 * C_uniPair) ^ 2 * (2 : ℝ) ^ 573 :=
      mul_lt_mul_of_pos_left (constantMainAuxiliaryOne hn) (by norm_num [C_uniPair])
    _ = (2 : ℝ) ^ 605 := by
      calc
        (2 * C_uniPair) ^ 2 * (2 : ℝ) ^ 573 =
            (2 : ℝ) ^ 32 * (2 : ℝ) ^ 573 := by norm_num [C_uniPair]
        _ = (2 : ℝ) ^ (32 + 573) := by rw [← pow_add]
        _ = (2 : ℝ) ^ 605 := by norm_num
end Auto
