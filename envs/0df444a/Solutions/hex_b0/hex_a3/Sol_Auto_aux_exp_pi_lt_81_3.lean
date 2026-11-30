-- Prove2me | solution 3 for Auto.aux_exp_pi_lt_81
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-28T17:54:18.620157+00:00
-- url     : https://prove2.me/submissions/1eebaf24-959c-493d-a28a-69c6b3b5d4c3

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
theorem _root_.solution : Real.exp Real.pi < 81  := by
  have h1 : Real.exp Real.pi < Real.exp 4 := Real.exp_lt_exp.mpr Real.pi_lt_four
  have h2 : Real.exp 4 = Real.exp 1 ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
  have h3 : Real.exp 1 ^ 4 < 3 ^ 4 := by
    apply pow_lt_pow_left₀ _ (Real.exp_pos _).le (by norm_num)
    exact lt_trans Real.exp_one_lt_d9 (by norm_num)
  linarith [show (3:ℝ)^4 = 81 by norm_num]


