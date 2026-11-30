-- Prove2me | solution 1 for Auto.aux_phiThree.factorA_scale_two_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T20:50:25.887563+00:00
-- url     : https://prove2.me/submissions/1c22ea1f-a3c0-4787-af19-8547a535a1e8

module
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Theorems.hex_94.hex_20.Thm_Auto_aux_phiThree_factorA_scale_two

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter Set
open scoped BigOperators FourierTransform Real ENNReal DomAddAct Convolution
noncomputable section
open Auto.aux_phiThree
namespace Auto.aux_phiThree
theorem _root_.solution (k : ℤ) (hk : (-2 : ℤ) ≤ k) :
    (2 : ℝ) ^ k * ((2 : ℝ) ^ (-k)) ^ (2 : ℕ) ≤ 4 := by
  rw [factorA_scale_two]
  calc
    (2 : ℝ) ^ (-k) ≤ (2 : ℝ) ^ (2 : ℤ) := by
      apply zpow_le_zpow_right₀ (by norm_num)
      omega
    _ = 4 := by norm_num
end Auto.aux_phiThree
