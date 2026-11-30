-- Prove2me | solution 1 for Auto.aux_mean_min_double
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T19:21:02.795133+00:00
-- url     : https://prove2.me/submissions/e2502d2c-d728-4538-8281-bcba968eb112

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution (z : ℝ) :
    min 1 (2 * z) ≤ 2 * min 1 z := by
  by_cases hzOne : 1 ≤ z
  · calc
      min 1 (2 * z) ≤ 1 := min_le_left _ _
      _ ≤ 2 * 1 := by norm_num
      _ = 2 * min 1 z := by rw [min_eq_left hzOne]
  · have hzOne' : z ≤ 1 := le_of_lt (lt_of_not_ge hzOne)
    calc
      min 1 (2 * z) ≤ 2 * z := min_le_right _ _
      _ = 2 * min 1 z := by rw [min_eq_right hzOne']
end Auto
