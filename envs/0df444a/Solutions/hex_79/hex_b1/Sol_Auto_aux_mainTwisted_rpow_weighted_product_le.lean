-- Prove2me | solution 1 for Auto.aux_mainTwisted_rpow_weighted_product_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T02:44:16.943994+00:00
-- url     : https://prove2.me/submissions/1f60c59f-51c1-4ddd-9eb0-bad5588687a8

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_3f.hex_bb.Def_LeanNct_Auto_Reduction_AToLambda
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Definitions.hex_3b.hex_3f.Def_LeanNct_Auto_Reduction_FinalReduction
public import Theorems.hex_e0.hex_4f.Thm_Auto_aux_mainTwisted_rpow_weighted_product

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
open Filter Finset Topology
open Filter Finset MeasureTheory
open scoped BigOperators ENNReal NNReal Real
namespace Auto
theorem _root_.solution (C : ℝ) (hC : 0 ≤ C) (q : ℕ) :
    ENNReal.ofReal (Real.rpow 2 ((q : ℝ) / 4)) *
      ENNReal.ofReal (C * Real.rpow 2 (-(((q + 1 : ℕ) : ℝ) / 2))) ≤
      ENNReal.ofReal (C * Real.rpow 2 (-((q : ℝ) / 4))) := by
  rw [aux_mainTwisted_rpow_weighted_product]
  apply ENNReal.ofReal_le_ofReal
  have hfactor : Real.rpow 2 (-(1 / 2 : ℝ) - ((q : ℝ) / 4)) ≤
      Real.rpow 2 (-((q : ℝ) / 4)) := by
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
    linarith
  exact mul_le_mul_of_nonneg_left hfactor hC
end Auto
