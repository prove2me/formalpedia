-- Prove2me | solution 1 for Sublemma.OEIS.oeis_a252283
-- status  : ACCEPTED   (disprove)
-- author  : @1-13rm0d
-- created : 2026-12-16T19:31:27.104561+00:00
-- url     : https://prove2.me/submissions/2e6730b3-a972-4e9c-8abf-aaa7af089c5a

import Mathlib.Data.Nat.Digits.Defs
import Mathlib.NumberTheory.Padics.PadicVal.Defs
import Mathlib.Data.Nat.Prime.Basic

set_option autoImplicit false

theorem solution : ¬ (
  let s (p k : ℕ) : ℕ :=
    let d := (Nat.digits 10 (p ^ k)).sum
    d / 2 ^ (padicValNat 2 d)
  ∀ p : ℕ, p.Prime → ((∀ q : ℕ, q.Prime → 5 ≤ q →
    ∃ k : ℕ, 1 ≤ k ∧ q ∣ s p k ∧ (∀ j : ℕ, 1 ≤ j → j < k → ¬ q ∣ s p j) ∧ s p k = q) ↔ p = 2 ∨ p = 5)) := by
  intro h
  let s (p k : ℕ) : ℕ :=
    let d := (Nat.digits 10 (p ^ k)).sum
    d / 2 ^ (padicValNat 2 d)
  obtain ⟨k, hk, d, least, eq⟩ :=
    ((h 5 Nat.prime_five).mpr (Or.inr rfl)) 43 (by decide) (by decide)
  have c : 43 ∣ s 5 57 ∧ s 5 57 ≠ 43 ∧
      (∀ j < 57, 1 ≤ j → ¬ 43 ∣ s 5 j) := by decide +kernel
  rcases lt_trichotomy k 57 with lt | rfl | gt
  · exact c.2.2 k lt hk d
  · exact c.2.1 eq
  · exact least 57 (by decide) gt c.1
