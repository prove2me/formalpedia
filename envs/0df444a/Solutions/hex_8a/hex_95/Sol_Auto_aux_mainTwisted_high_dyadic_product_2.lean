-- Prove2me | solution 2 for Auto.aux_mainTwisted_high_dyadic_product
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:55:11.741265+00:00
-- url     : https://prove2.me/submissions/28cbee5a-0ed7-4bac-b498-1b880774c70a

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
open Filter Finset Topology
open Filter Finset MeasureTheory
open scoped BigOperators ENNReal NNReal Real
namespace Auto
theorem _root_.solution (q : ℕ) :
    ((2 : ℝ) ^ q) * (2 : ℝ) ^ (-2 * ((q + 1 : ℕ) : ℤ)) =
      (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ q := by
  rw [← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
  have hpow : ((q : ℤ) + -2 * ((q + 1 : ℕ) : ℤ)) = -2 + -(q : ℤ) := by
    push_cast
    ring
  rw [hpow, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
  rw [zpow_neg, zpow_neg, zpow_natCast, ← inv_pow]
  norm_num
end Auto
