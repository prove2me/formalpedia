-- Prove2me | solution 2 for LefebvreLemmas.nt_consecutive_products_not_square
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-11T18:18:38.612934+00:00
-- url     : https://prove2.me/submissions/3efe879c-d99d-476a-937e-e596cd891d27

import Mathlib

set_option autoImplicit false

theorem solution (n : ℕ) (hn : 0 < n) :
    ¬ IsSquare (n * (n + 1)) ∧ ¬ IsSquare (n * (n + 1) * (n + 2) * (n + 3)) := by
  constructor
  · rintro ⟨r, hr⟩
    have h1 : n * n < r * r := by rw [← hr]; nlinarith
    have h2 : r * r < (n + 1) * (n + 1) := by rw [← hr]; nlinarith
    have h3 : n < r := by nlinarith
    have h4 : r < n + 1 := by nlinarith
    omega
  · rintro ⟨r, hr⟩
    have e : n * (n + 1) * (n + 2) * (n + 3) + 1 = (n ^ 2 + 3 * n + 1) * (n ^ 2 + 3 * n + 1) := by
      ring
    obtain ⟨s, hsd⟩ : ∃ s, s = n ^ 2 + 3 * n + 1 := ⟨_, rfl⟩
    rw [← hsd] at e
    have hs : 2 ≤ s := by rw [hsd]; nlinarith
    have h1 : r * r < s * s := by omega
    have h2 : (s - 1) * (s - 1) < r * r := by
      have : (s - 1) * (s - 1) + 2 * s = s * s + 1 := by
        obtain ⟨t, rfl⟩ : ∃ t, s = t + 1 := ⟨s - 1, by omega⟩
        simp only [Nat.add_sub_cancel]; ring
      omega
    have h3 : r < s := by nlinarith
    have h4 : s - 1 < r := by nlinarith
    omega
