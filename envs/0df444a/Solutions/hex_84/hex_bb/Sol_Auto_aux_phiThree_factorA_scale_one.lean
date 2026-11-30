-- Prove2me | solution 1 for Auto.aux_phiThree.factorA_scale_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T20:39:50.806047+00:00
-- url     : https://prove2.me/submissions/8494f5c6-87d2-4034-bb5e-30ab32f6e212

module
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter Set
open scoped BigOperators FourierTransform Real ENNReal DomAddAct Convolution
noncomputable section
open Auto.aux_phiThree
namespace Auto.aux_phiThree
theorem _root_.solution (k : ℤ) :
    (2 : ℝ) ^ k * ((2 : ℝ) ^ (-k)) ^ (1 : ℕ) = 1 := by
  rw [pow_one, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
  norm_num
end Auto.aux_phiThree
