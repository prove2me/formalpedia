-- Prove2me | solution 2 for Auto.aux_leftBumpOneShort_rpow_zpow_product_le_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:37:51.88497+00:00
-- url     : https://prove2.me/submissions/a5fe57a4-8ffb-45c9-ba83-232b3c1c0483

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_3f.hex_bb.Def_LeanNct_Auto_Reduction_AToLambda
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Definitions.hex_3b.hex_3f.Def_LeanNct_Auto_Reduction_FinalReduction
public import Theorems.hex_57.hex_c4.Thm_Auto_aux_leftBumpOneShort_rpow_zpow_product_eq

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution
    (k : ℤ) (hk : k ≤ -1) :
    Real.rpow 2 (-(3 : ℝ) * (k : ℝ) / 2) * (2 : ℝ) ^ (2 * k) ≤ 1 := by
  rw [aux_leftBumpOneShort_rpow_zpow_product_eq]
  apply Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
  have hkreal : (k : ℝ) ≤ -1 := by exact_mod_cast hk
  linarith
end Auto
