-- Prove2me | solution 1 for Auto.aux_standardBumpIntervalDensity_integral_one
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-28T17:58:01.013363+00:00
-- url     : https://prove2.me/submissions/f5a544d8-76df-46a9-a454-d242d74c4344

import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
import Mathlib.Tactic

set_option autoImplicit true
section
section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
theorem _root_.solution (r : ℝ) (hr : 0 < r) :
    ∫ t : ℝ, aux_standardBumpIntervalDensity r t = 1  := by
  unfold aux_standardBumpIntervalDensity
  rw [integral_const_mul, integral_indicator measurableSet_Icc]
  simp [Real.volume_real_Icc]
  rw [max_eq_left (by linarith)]
  field_simp
  ring


