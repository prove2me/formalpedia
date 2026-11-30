-- Prove2me | solution 2 for Auto.aux_leftBumpOneShort_rpow_zpow_product_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:37:05.234379+00:00
-- url     : https://prove2.me/submissions/666c5a26-9bae-4b9d-9643-81cab3a2c549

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
    Real.rpow 2 (-(3 : ℝ) * (k : ℝ) / 2) * (2 : ℝ) ^ (2 * k) =
      Real.rpow 2 ((k : ℝ) / 2) := by
  have htwo : 0 < (2 : ℝ) := by norm_num
  rw [show (2 : ℝ) ^ (2 * k) = Real.rpow 2 ((2 * k : ℤ) : ℝ) by
    exact (Real.rpow_intCast 2 (2 * k)).symm]
  calc
    Real.rpow 2 (-(3 : ℝ) * (k : ℝ) / 2) *
        Real.rpow 2 ((2 * k : ℤ) : ℝ) =
        Real.rpow 2 (-(3 : ℝ) * (k : ℝ) / 2 + ((2 * k : ℤ) : ℝ)) :=
      (Real.rpow_add htwo _ _).symm
    _ = Real.rpow 2 ((k : ℝ) / 2) := by
      congr 1
      push_cast
      ring
end Auto
