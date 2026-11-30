-- Prove2me | solution 1 for Auto.aux_intervalIndicatorFourier_eq_two_mul_sinc
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T15:33:50.78222+00:00
-- url     : https://prove2.me/submissions/0330242f-1eec-448c-bbe0-17b201b1220a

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
theorem _root_.solution (r x : ℝ) :
    aux_intervalIndicatorFourier r x =
      2 * r * Real.sinc (2 * Real.pi * r * x) := by
  by_cases hx : x = 0
  · simp [aux_intervalIndicatorFourier, hx]
  by_cases hr : r = 0
  · simp [aux_intervalIndicatorFourier, hx, hr]
  rw [aux_intervalIndicatorFourier, if_neg hx]
  rw [Real.sinc_of_ne_zero]
  · field_simp [hx, hr, Real.pi_ne_zero]
  · exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) hr) hx
end Auto
