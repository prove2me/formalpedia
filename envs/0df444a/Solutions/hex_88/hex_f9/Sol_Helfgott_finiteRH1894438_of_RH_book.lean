-- Prove2me | solution 1 for Helfgott.finiteRH1894438_of_RH_book
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-13T11:12:35.321279+00:00
-- url     : https://prove2.me/submissions/4c4674bc-146d-443c-aff1-1b95f5446f9a

import Mathlib
import Theorems.hex_4e.hex_f5.Thm_RH_RiemannHypothesis

theorem solution :
    (∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → |ρ.im| ≤ 1894438.5122 → ρ.re = 1 / 2) := by
  intro ρ hz h0 h1 him
  have htriv : ¬ ∃ n : ℕ, ρ = -2 * (n + 1) := by
    rintro ⟨n, rfl⟩
    norm_num at h0
    have hn : (0 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Nat.zero_le n)
    nlinarith
  have hne : ρ ≠ 1 := by
    intro h
    rw [h] at h1
    norm_num at h1
  exact RH.RiemannHypothesis ρ hz htriv hne
