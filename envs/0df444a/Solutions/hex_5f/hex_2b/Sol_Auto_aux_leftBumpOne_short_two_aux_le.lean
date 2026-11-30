-- Prove2me | solution 1 for Auto.aux_leftBumpOne_short_two_aux_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:50:53.372136+00:00
-- url     : https://prove2.me/submissions/0a25234b-affb-4444-83a6-b9b4b6ea0614

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_3f.hex_bb.Def_LeanNct_Auto_Reduction_AToLambda
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Definitions.hex_3b.hex_3f.Def_LeanNct_Auto_Reduction_FinalReduction
public import Theorems.hex_b9.hex_bb.Thm_Auto_constantThetaDecay
public import Theorems.hex_a8.hex_1c.Thm_Auto_constantThetaPrimitive


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution :
    C_leftBumpOneShortTwoAuxiliary ≤ (2 : ℝ) ^ 31 := by
  unfold C_leftBumpOneShortTwoAuxiliary
  apply max_le
  · exact (constantThetaPrimitive 2 (by norm_num) (by norm_num [N_uniPair])).2
  · apply max_le
    · calc
        C_thetaDecay 2 ≤ (2 : ℝ) ^ (2 * 2 + 17) :=
          constantThetaDecay 2 (by norm_num) (by norm_num)
        _ ≤ (2 : ℝ) ^ 31 := by norm_num
    · calc
        C_thetaDecay 3 ≤ (2 : ℝ) ^ (2 * 3 + 17) :=
          constantThetaDecay 3 (by norm_num) (by norm_num)
        _ ≤ (2 : ℝ) ^ 31 := by norm_num
end Auto
