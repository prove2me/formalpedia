-- Prove2me | solution 1 for ascPochhammer_eq_sum_stirlingFirst
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:38:25.115082+00:00
-- url     : https://prove2.me/submissions/7cb77364-bf46-48b5-a659-30a31f54dd6f

module
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Mathlib.Combinatorics.Enumerative.Stirling
public import Mathlib.Algebra.Polynomial.Degree.Support
public import Mathlib.Algebra.Polynomial.Eval.SMul
public import Definitions.hex_e4.hex_32.Def_Pochhammer_PochhammerTransform

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
variable (R : Type*) [CommRing R]
theorem _root_.solution (n : ℕ) :
    ascPochhammer R n =
      ∑ k ∈ Finset.range (n + 1), Polynomial.monomial k (n.stirlingFirst k : R) := by
  ext j
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_monomial, Finset.sum_ite_eq']
  split_ifs with h
  · simp only [coeff_ascPochhammer]
  · rw [coeff_ascPochhammer]
    have h_lt : n < j := by
      by_contra h_not_lt
      have h_j : j < n + 1 := by omega
      exact h (Finset.mem_range.mpr h_j)
    simp [Nat.stirlingFirst_eq_zero_of_lt h_lt]
