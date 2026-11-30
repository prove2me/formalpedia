-- Prove2me | solution 1 for gap_semiprime_ge_even
-- status  : ACCEPTED   (prove)
-- author  : @mwm
-- created : 2026-11-27T16:18:01.935461+00:00
-- url     : https://prove2.me/submissions/e88d0063-d18c-4c93-a3f4-3dd1a596d4f0

import Mathlib
import Definitions.hex_94.hex_d9.Def_IsEdenicSemiprime
import Definitions.hex_5e.hex_45.Def_IsGapSemiprime
import Definitions.hex_12.hex_24.Def_IsCousinSemiprime
import Definitions.hex_dc.hex_b6.Def_semiprimeCounting

theorem solution (k n : ℕ) (hk : k % 2 = 0) (hk0 : 0 < k)
    (h : IsGapSemiprime k n) : 3 * (k + 3) ≤ n := by
  obtain ⟨p, hp, hq, rfl⟩ := h
  have hp2 : 2 ≤ p := hp.two_le
  have hpe : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with h2 | hodd
    · rw [h2] at hq
      have hk2 : (2 + k) % 2 = 0 := by omega
      rcases hq.eq_two_or_odd with h2' | hodd'
      · omega
      · omega
    · exact hodd
  have h1 : 3 * (3 + k) ≤ p * (p + k) := Nat.mul_le_mul (by omega) (by omega)
  rw [show 3 * (k + 3) = 3 * (3 + k) from by ring]
  exact h1
