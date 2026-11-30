-- Prove2me | solution 2 for Auto.aux_leftBumpOne_leftBumpOne_weight_identity
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:45:46.371152+00:00
-- url     : https://prove2.me/submissions/14eacb11-c207-4fa9-a1e8-d80206f1cf44

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_3f.hex_bb.Def_LeanNct_Auto_Reduction_AToLambda
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Definitions.hex_3b.hex_3f.Def_LeanNct_Auto_Reduction_FinalReduction

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution (k : ℤ) :
    (ENNReal.ofReal (Real.rpow 2 (-(3 : ℝ) * (k : ℝ) / 2)))⁻¹ ^ ((2 : ℝ)⁻¹) *
      (ENNReal.ofReal (Real.rpow 2 ((k : ℝ) / 2)))⁻¹ ^ ((2 : ℝ)⁻¹) =
        ENNReal.ofReal (Real.rpow 2 ((k : ℝ) / 2)) := by
  let a : ℝ := -(3 : ℝ) * (k : ℝ) / 2
  let b : ℝ := (k : ℝ) / 2
  have htwo : (ENNReal.ofReal (2 : ℝ)) ≠ 0 := by norm_num
  have htwo_top : (ENNReal.ofReal (2 : ℝ)) ≠ ∞ := by norm_num
  change (ENNReal.ofReal (Real.rpow 2 a))⁻¹ ^ ((2 : ℝ)⁻¹) *
      (ENNReal.ofReal (Real.rpow 2 b))⁻¹ ^ ((2 : ℝ)⁻¹) =
        ENNReal.ofReal (Real.rpow 2 b)
  have ha : ENNReal.ofReal (Real.rpow 2 a) = (ENNReal.ofReal (2 : ℝ)) ^ a :=
    (ENNReal.ofReal_rpow_of_pos (by norm_num : (0 : ℝ) < 2)).symm
  have hb : ENNReal.ofReal (Real.rpow 2 b) = (ENNReal.ofReal (2 : ℝ)) ^ b :=
    (ENNReal.ofReal_rpow_of_pos (by norm_num : (0 : ℝ) < 2)).symm
  rw [ha, hb,
    ← ENNReal.rpow_neg, ← ENNReal.rpow_neg,
    ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
    ← ENNReal.rpow_add _ _ htwo htwo_top]
  congr 1
  dsimp [a, b]
  ring
end Auto
