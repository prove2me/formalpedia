-- Prove2me | solution 1 for Auto.aux_constantMainAuxOne_sharp
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:23:32.163342+00:00
-- url     : https://prove2.me/submissions/5a089fcb-ec8f-4de7-82df-b0e5359035a9

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_3f.hex_bb.Def_LeanNct_Auto_Reduction_AToLambda
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Definitions.hex_3b.hex_3f.Def_LeanNct_Auto_Reduction_FinalReduction
public import Theorems.hex_dd.hex_a9.Thm_Auto_aux_constantWhitneyProductReduction_sharp

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution {n : ℕ} (hn : 2 ≤ n) :
    C_mainAuxOne n < (1397 / 2048 : ℝ) * (2 : ℝ) ^ 573 := by
  unfold C_mainAuxOne
  calc
    (2 : ℝ) ^ 4 * C_inductPositiveTermsReductionWhitneyProduct n <
        (2 : ℝ) ^ 4 * ((1397 / 2048 : ℝ) * (2 : ℝ) ^ 569) :=
      mul_lt_mul_of_pos_left (aux_constantWhitneyProductReduction_sharp hn) (by positivity)
    _ = (1397 / 2048 : ℝ) * (2 : ℝ) ^ 573 := by
      calc
        (2 : ℝ) ^ 4 * ((1397 / 2048 : ℝ) * (2 : ℝ) ^ 569) =
            (1397 / 2048 : ℝ) * ((2 : ℝ) ^ 4 * (2 : ℝ) ^ 569) := by
              set_option exponentiation.threshold 1000 in
                ring
        _ = (1397 / 2048 : ℝ) * (2 : ℝ) ^ 573 := by rw [← pow_add]
end Auto
