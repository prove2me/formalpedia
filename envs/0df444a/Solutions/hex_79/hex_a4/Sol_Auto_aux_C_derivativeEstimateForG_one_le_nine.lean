-- Prove2me | solution 1 for Auto.aux_C_derivativeEstimateForG_one_le_nine
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T19:12:03.71106+00:00
-- url     : https://prove2.me/submissions/78ac751d-b2de-4b75-a071-a0c924116ccd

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
    C_derivativeEstimateForG 1 ≤ 9 := by
  calc
    C_derivativeEstimateForG 1 ≤ ((1 : ℕ).factorial : ℝ) * (3 : ℝ) ^ (1 + 1) :=
      aux_C_derivativeEstimateForG_le 1
    _ = 9 := by norm_num
end Auto
