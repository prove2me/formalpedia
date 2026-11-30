-- Prove2me | solution 2 for Auto.aux_descFactorial_le_two_pow
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T17:50:56.200581+00:00
-- url     : https://prove2.me/submissions/15bd27cb-267d-41d5-9d9b-b51fd96c7c71

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_8a.hex_1f.Thm_Auto_aux_factorial_le_two_pow_sq

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution (m q : ℕ) :
    m.descFactorial q ≤ 2 ^ (m + q ^ 2) := by
  rw [Nat.descFactorial_eq_factorial_mul_choose]
  calc
    q.factorial * m.choose q ≤ 2 ^ (q ^ 2) * 2 ^ m :=
      Nat.mul_le_mul (aux_factorial_le_two_pow_sq q) (Nat.choose_le_two_pow m q)
    _ = 2 ^ (m + q ^ 2) := by rw [← pow_add]; congr 1; omega
end Auto
