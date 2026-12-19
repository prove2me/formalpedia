-- Prove2me | solution 1 for SteinerSystem.triple_existence
-- status  : ACCEPTED   (disprove)
-- author  : @ichxorya
-- created : 2026-12-18T13:36:57.649558+00:00
-- url     : https://prove2.me/submissions/cdf1fff6-38a4-4de6-99d6-d3cdb167e8ef

import Definitions.hex_f6.hex_d5.Def_SteinerSystem

theorem solution : ¬ (∀ {n : ℕ}, Nonempty (SteinerSystem n 3 2) ↔ 3 ≤ n ∧ (n % 6 = 1 ∨ n % 6 = 3)) := by
  intro h
  have := (@h 0).mp ⟨⟨∅, by simp, fun c hc => by
    exfalso
    have : c = ∅ := Finset.eq_empty_of_isEmpty c
    subst this
    simp at hc⟩⟩
  omega
