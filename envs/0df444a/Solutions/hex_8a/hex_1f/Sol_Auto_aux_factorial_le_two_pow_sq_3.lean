-- Prove2me | solution 3 for Auto.aux_factorial_le_two_pow_sq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-11-29T02:49:03.274133+00:00
-- url     : https://prove2.me/submissions/6abe0171-f0eb-4779-85d8-c7dd00d9ead8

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

theorem solution (n : ℕ) : n.factorial ≤ 2 ^ (n ^ 2) := by
  calc n.factorial ≤ n ^ n := Nat.factorial_le_pow n
    _ ≤ (2 ^ n) ^ n := Nat.pow_le_pow_left (Nat.lt_two_pow_self).le n
    _ = 2 ^ (n ^ 2) := by rw [← pow_mul, sq]

