-- Prove2me | solution 1 for WilsonFactorials.super_wilson
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:12:14.394858+00:00
-- url     : https://prove2.me/submissions/e5ea3004-b723-404c-bfba-2a2df99aca09

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.NumberTheory.Wilson
import Mathlib.Data.Nat.Factorial.DoubleFactorial
import Mathlib.Data.Nat.Factorial.SuperFactorial
import Definitions.hex_fd.hex_26.Def_WilsonFactorials
import Theorems.hex_9a.hex_4a.Thm_WilsonFactorials_reflection

open Nat Finset

private lemma odd_product {p : ℕ} [Fact p.Prime] (m : ℕ) (h : 2 * m + 1 = p) :
    (∏ i ∈ range m, ((2 * i + 1)! : ZMod p)) ^ 2 = 1 := by
  let f := fun i : ℕ => ((2 * i + 1)! : ZMod p)
  change (∏ i ∈ range m, f i) ^ 2 = 1
  rw [sq]
  conv_lhs => rhs; rw [← prod_range_reflect f m]
  rw [← prod_mul_distrib]
  apply prod_eq_one
  intro i hi
  simp only [mem_range] at hi
  unfold f
  rw [WilsonFactorials.reflection _ _ (by omega), show 2 * i + 1 + 1 = 2 * (i + 1) by omega, pow_mul]
  simp

theorem solution (p : ℕ) (hp : p.Prime) :
    superFactorial (p - 1) ≡ doubleFactorial (p - 1) [MOD p] := by
  by_cases h : p = 2
  · subst p; decide
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨m, hm⟩ := hp.odd_of_ne_two h
  rw [← ZMod.natCast_eq_natCast_iff, show p - 1 = 2 * m by omega,
    superFactorial_two_mul, doubleFactorial_two_mul]
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_prod, odd_product m hm.symm, one_mul]
