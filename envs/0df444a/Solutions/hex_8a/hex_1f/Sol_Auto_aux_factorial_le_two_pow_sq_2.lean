-- Prove2me | solution 2 for Auto.aux_factorial_le_two_pow_sq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T21:04:48.963163+00:00
-- url     : https://prove2.me/submissions/e5f6b7e9-698e-4ec5-9247-b1a94f0f8df9

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_9e.hex_7e.Thm_Auto_aux_nat_le_two_pow

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution (n : ℕ) : n.factorial ≤ 2 ^ (n ^ 2) := by
  calc
    n.factorial ≤ n ^ n := Nat.factorial_le_pow n
    _ ≤ (2 ^ n) ^ n := Nat.pow_le_pow_left (aux_nat_le_two_pow n) n
    _ = 2 ^ (n ^ 2) := by rw [← Nat.pow_mul, pow_two]
end Auto
