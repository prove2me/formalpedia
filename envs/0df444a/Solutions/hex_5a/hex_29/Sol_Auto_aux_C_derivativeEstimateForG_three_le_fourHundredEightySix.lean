-- Prove2me | solution 1 for Auto.aux_C_derivativeEstimateForG_three_le_fourHundredEightySix
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T19:12:48.964551+00:00
-- url     : https://prove2.me/submissions/e8b592e7-2a56-4d98-b098-cbd487c82f8d

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_3f.hex_6c.Thm_Auto_aux_C_derivativeEstimateForG_le

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution :
    C_derivativeEstimateForG 3 ≤ 486 := by
  calc
    C_derivativeEstimateForG 3 ≤ ((3 : ℕ).factorial : ℝ) * (3 : ℝ) ^ (3 + 1) :=
      aux_C_derivativeEstimateForG_le 3
    _ = 486 := by norm_num
end Auto
