-- Prove2me | solution 1 for natDegree_ascPochhammerTransform
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:39:23.234531+00:00
-- url     : https://prove2.me/submissions/7f813b38-606c-4562-b4a9-ac28a869a88e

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
theorem _root_.solution (p : Polynomial R) :
    (ascPochhammerTransform R p).natDegree = p.natDegree := by
  by_cases hp : p = 0
  · subst p
    simp
  · apply Polynomial.eq_natDegree_of_le_mem_support
    · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro N hN
      rw [coeff_ascPochhammerTransform_eq_sum_range]
      apply Finset.sum_eq_zero
      intro n hn
      have hnle : n ≤ p.natDegree :=
        Nat.le_of_lt_succ (Finset.mem_range.mp hn)
      have hnN : n < N :=
        Nat.lt_of_le_of_lt hnle hN
      simp [Nat.stirlingFirst_eq_zero_of_lt hnN]
    · rw [Polynomial.mem_support_iff]
      rw [coeff_natDegree_ascPochhammerTransform R p]
      exact Polynomial.mem_support_iff.mp
        (Polynomial.natDegree_mem_support_of_nonzero hp)
