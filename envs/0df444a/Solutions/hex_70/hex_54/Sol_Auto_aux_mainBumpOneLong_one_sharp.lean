-- Prove2me | solution 1 for Auto.aux_mainBumpOneLong_one_sharp
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:28:32.845494+00:00
-- url     : https://prove2.me/submissions/e81a7d83-5c6a-4df4-9296-612952a7cd29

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
    C_mainBumpOneLongOne n < (1397 / 2048 : ℝ) * (2 : ℝ) ^ 605 := by
  unfold C_mainBumpOneLongOne
  calc
    (2 * C_uniPair) ^ 2 * C_mainAuxOne n <
        (2 * C_uniPair) ^ 2 * ((1397 / 2048 : ℝ) * (2 : ℝ) ^ 573) :=
      mul_lt_mul_of_pos_left (aux_constantMainAuxOne_sharp hn)
        (by norm_num [C_uniPair])
    _ = (1397 / 2048 : ℝ) * (2 : ℝ) ^ 605 := by
      calc
        (2 * C_uniPair) ^ 2 * ((1397 / 2048 : ℝ) * (2 : ℝ) ^ 573) =
            (2 : ℝ) ^ 32 * ((1397 / 2048 : ℝ) * (2 : ℝ) ^ 573) := by
              norm_num [C_uniPair]
        _ = (1397 / 2048 : ℝ) * ((2 : ℝ) ^ 32 * (2 : ℝ) ^ 573) := by
              set_option exponentiation.threshold 1000 in
                ring
        _ = (1397 / 2048 : ℝ) * (2 : ℝ) ^ 605 := by
          rw [← pow_add]
end Auto
