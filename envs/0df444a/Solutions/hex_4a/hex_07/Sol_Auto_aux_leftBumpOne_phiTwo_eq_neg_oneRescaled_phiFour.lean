-- Prove2me | solution 1 for Auto.aux_leftBumpOne_phiTwo_eq_neg_oneRescaled_phiFour
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:52:21.061227+00:00
-- url     : https://prove2.me/submissions/3b9f727c-4e80-46cc-87b2-bde8b779f3cf

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_3f.hex_bb.Def_LeanNct_Auto_Reduction_AToLambda
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Definitions.hex_3b.hex_3f.Def_LeanNct_Auto_Reduction_FinalReduction
public import Theorems.hex_87.hex_7d.Thm_Auto_aux_leftBumpOne_conv_Ici_one_eq_conv_Ici_zero_shift
public import Theorems.hex_9c.hex_9d.Thm_Auto_aux_leftBumpOne_conv_Ici_zero_rescaled_theta_eq

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution (b : windowBasedBumpFunctions)
    (k : ℤ) :
    windowBasedBumpFunctions.phiTwo b k =
      -aux_oneRescaled ((2 : ℝ) ^ k) (windowBasedBumpFunctions.phiFour b k) := by
  funext x
  let a : ℝ := (2 : ℝ) ^ k
  have ha : 0 < a := by
    dsimp [a]
    positivity
  rw [show windowBasedBumpFunctions.phiTwo b k x =
      -Auto.aux_realConvolution
        (Auto.aux_indicator (Set.Ici 0))
        (Auto.aux_realRescaled a
          (windowBasedBumpFunctions.theta b)) (x - 1) by
          dsimp [windowBasedBumpFunctions.phiTwo, a]
          rw [aux_leftBumpOne_conv_Ici_one_eq_conv_Ici_zero_shift]
    , aux_leftBumpOne_conv_Ici_zero_rescaled_theta_eq b a (x - 1) ha]
  have hprod : (2 : ℝ) ^ k * (2 : ℝ) ^ (-k) = 1 := by
    rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    norm_num
  dsimp [a, windowBasedBumpFunctions.phiFour, aux_oneRescaled]
  field_simp [ha.ne']
  rw [hprod]
end Auto
