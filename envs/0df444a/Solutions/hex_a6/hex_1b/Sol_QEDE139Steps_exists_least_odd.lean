-- Prove2me | solution 1 for QEDE139Steps.exists_least_odd
-- status  : ACCEPTED   (prove)
-- author  : @entmoot
-- created : 2026-12-12T02:04:30.168073+00:00
-- url     : https://prove2.me/submissions/fee73c55-235d-45c0-96c2-b6a4947cd957

import Mathlib
import Definitions.hex_2e.hex_c9.Def_QED_E139

theorem solution (y : ℚ) (hy : 0 < y) : ∃ n, OpenProblems.QEDE139.IsLeastOdd n y := by
  classical
  have hex : ∃ m : ℕ, Odd m ∧ (1 : ℚ) / (m : ℚ) ≤ y := by
    set N : ℕ := ⌈1 / y⌉₊ with hN
    have h1 : 1 / y ≤ (N : ℚ) := Nat.le_ceil _
    have h2 : 1 ≤ (N : ℚ) * y := by
      rwa [div_le_iff₀ hy] at h1
    refine ⟨2 * N + 1, ⟨N, rfl⟩, ?_⟩
    rw [div_le_iff₀ (by positivity)]
    push_cast
    nlinarith [hy, h2, (Nat.cast_nonneg N : (0 : ℚ) ≤ N)]
  refine ⟨Nat.find hex, (Nat.find_spec hex).1, (Nat.find_spec hex).2,
    fun m hm hb => Nat.find_min' hex ⟨hm, hb⟩⟩
