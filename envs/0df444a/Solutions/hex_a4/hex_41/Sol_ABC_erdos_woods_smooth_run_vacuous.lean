-- Prove2me | solution 1 for ABC.erdos_woods_smooth_run_vacuous
-- status  : ACCEPTED   (prove)
-- author  : @loader3229
-- created : 2026-12-13T09:19:49.598544+00:00
-- url     : https://prove2.me/submissions/83374fad-e39d-46a1-8480-a82a12075021

import Mathlib

set_option autoImplicit false

theorem solution (N : ℕ) :
    ∃ d x : ℕ, 1 ≤ d ∧ 1 ≤ x ∧
      ∀ i : ℕ, i < N → ∀ p : ℕ, Nat.Prime p → p ∣ x + i → p ∣ d := by
  refine ⟨(N + 1).factorial, 1, Nat.factorial_pos _, le_refl 1, ?_⟩
  intro i hi p hp hpdiv
  have h1 : 1 ≤ 1 + i := by omega
  have h2 : 1 + i ≤ N + 1 := by omega
  exact hpdiv.trans (Nat.dvd_factorial h1 h2)
