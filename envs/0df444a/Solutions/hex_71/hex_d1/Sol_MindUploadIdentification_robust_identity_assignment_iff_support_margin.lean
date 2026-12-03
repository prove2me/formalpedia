-- Prove2me | solution 1 for MindUploadIdentification.robust_identity_assignment_iff_support_margin
-- status  : ACCEPTED   (prove)
-- author  : @sockpaprika
-- created : 2026-12-03T04:58:32.968764+00:00
-- url     : https://prove2.me/submissions/14a7e858-e564-4d06-a312-0bf92a8a47c4

import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
open scoped BigOperators

theorem solution
    (n : Nat) (S : Fin n → Fin n → ℝ) (ε : ℝ) (he : 0 ≤ ε)
    (admissible : (Fin n → Fin n) → Prop) :
    (∀ E : Fin n → Fin n → ℝ, (∀ i j, |E i j| ≤ ε) →
      ∀ π : Fin n → Fin n, Function.Bijective π → admissible π → π ≠ id →
        0 < ∑ j, ((S j j + E j j) - (S (π j) j + E (π j) j))) ↔
    (∀ π : Fin n → Fin n, Function.Bijective π → admissible π → π ≠ id →
      2 * ε * ((Finset.univ.filter (fun j => π j ≠ j)).card : ℝ) <
        ∑ j, (S j j - S (π j) j)) := by
  classical
  let penalty (π : Fin n → Fin n) (j : Fin n) : ℝ := if π j ≠ j then 2 * ε else 0
  have cost (π : Fin n → Fin n) :
      ∑ j, penalty π j = 2 * ε * ((Finset.univ.filter (fun j => π j ≠ j)).card : ℝ) := by
    unfold penalty
    rw [← Finset.sum_filter]
    simp [nsmul_eq_mul, mul_comm]
  constructor
  · intro h π hb ha hn
    let E (i j : Fin n) : ℝ := if i = j then -ε else ε
    have hE (i j : Fin n) : |E i j| ≤ ε := by
      by_cases hij : i = j <;> simp [E, hij, abs_of_nonneg he]
    have hh := h E hE π hb ha hn
    have each (j : Fin n) : S j j + E j j - (S (π j) j + E (π j) j) =
        (S j j - S (π j) j) - penalty π j := by
      by_cases hj : π j = j <;> simp [E, penalty, hj]
      linarith
    simp_rw [each] at hh
    rw [Finset.sum_sub_distrib, cost] at hh
    linarith
  · intro h E hE π hb ha hn
    have gross := h π hb ha hn
    rw [← cost, ← sub_pos] at gross
    apply lt_of_lt_of_le gross
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_le_sum
    intro j _
    by_cases hj : π j = j
    · simp [penalty, hj]
    · simp only [penalty, if_pos hj]
      have h1 := (abs_le.mp (hE j j)).1
      have h2 := (abs_le.mp (hE (π j) j)).2
      linarith
