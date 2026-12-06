-- Prove2me | solution 1 for PvsNP.product_of_clause_failure_counts_vanishes_iff_satisfiable
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-12-05T19:34:20.310302+00:00
-- url     : https://prove2.me/submissions/964190a2-9f0c-48fc-b3f4-0390058cbaf9

import Mathlib

namespace PvsNP.WeightedProductSat

open scoped BigOperators

variable {Assignment : Type*} [Fintype Assignment] {m : ℕ}

def failedClauses (clauses : Fin m → Assignment → Bool) (a : Assignment) : Finset (Fin m) :=
  Finset.univ.filter fun j => clauses j a = false

omit [Fintype Assignment] in
theorem failed_empty_iff (clauses : Fin m → Assignment → Bool) (a : Assignment) :
    failedClauses clauses a = ∅ ↔ ∀ j, clauses j a = true := by
  constructor
  · intro empty j
    by_cases h : clauses j a = false
    · have member : j ∈ failedClauses clauses a := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
      simp [empty] at member
    · cases hbit : clauses j a <;> simp_all
  · intro success
    ext j
    simp [failedClauses, success]

/-- A field scalar counts failed clauses without aliasing a nonzero count to zero.
The product over all assignments therefore detects existence of a satisfying assignment. -/
theorem product_zero_iff_sat (p : ℕ) [Fact p.Prime] (large : m < p)
    (clauses : Fin m → Assignment → Bool) :
    (∏ a : Assignment, ((failedClauses clauses a).card : ZMod p)) = 0 ↔
      ∃ a : Assignment, ∀ j, clauses j a = true := by
  rw [Finset.prod_eq_zero_iff]
  constructor
  · rintro ⟨a, _, zero⟩
    have divides := (ZMod.natCast_eq_zero_iff (failedClauses clauses a).card p).mp zero
    have cardBound : (failedClauses clauses a).card ≤ m := by
      simpa using Finset.card_le_univ (failedClauses clauses a)
    have emptyCard : (failedClauses clauses a).card = 0 := by
      by_contra nonzero
      have := Nat.le_of_dvd (Nat.pos_of_ne_zero nonzero) divides
      omega
    exact ⟨a, (failed_empty_iff clauses a).mp (Finset.card_eq_zero.mp emptyCard)⟩
  · rintro ⟨a, sat⟩
    refine ⟨a, Finset.mem_univ _, ?_⟩
    rw [(failed_empty_iff clauses a).mpr sat]
    simp

end PvsNP.WeightedProductSat

theorem solution {Assignment : Type} [Fintype Assignment] {m : ℕ}
    (p : ℕ) [Fact p.Prime] (large : m < p)
    (clauses : Fin m → Assignment → Bool) :
    (Finset.univ.prod fun a : Assignment =>
      ((Finset.univ.filter fun j : Fin m => clauses j a = false).card : ZMod p)) = 0 ↔
      ∃ a : Assignment, ∀ j, clauses j a = true := by
  exact PvsNP.WeightedProductSat.product_zero_iff_sat p large clauses
