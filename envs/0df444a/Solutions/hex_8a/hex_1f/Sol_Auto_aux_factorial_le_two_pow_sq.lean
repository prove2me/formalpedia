-- Prove2me | solution 1 for Auto.aux_factorial_le_two_pow_sq
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-28T17:55:31.57614+00:00
-- url     : https://prove2.me/submissions/f856eb00-d079-4f0b-a616-5bc76d3dc035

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
theorem _root_.solution (n : ℕ) : n.factorial ≤ 2 ^ (n ^ 2)  := by
  refine le_trans (Nat.factorial_le_pow n) ?_
  have h : n ≤ 2^n := (Nat.lt_two_pow_self).le
  calc n^n ≤ (2^n)^n := Nat.pow_le_pow_left h n
    _ = 2^(n^2) := by rw [← pow_mul, sq]


