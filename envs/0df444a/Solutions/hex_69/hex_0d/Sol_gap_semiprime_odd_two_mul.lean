-- Prove2me | solution 1 for gap_semiprime_odd_two_mul
-- status  : ACCEPTED   (prove)
-- author  : @mwm
-- created : 2026-11-27T16:17:20.889543+00:00
-- url     : https://prove2.me/submissions/f31c38db-fa69-4857-904e-ade4d4873026

import Mathlib
import Definitions.hex_94.hex_d9.Def_IsEdenicSemiprime
import Definitions.hex_5e.hex_45.Def_IsGapSemiprime
import Definitions.hex_12.hex_24.Def_IsCousinSemiprime
import Definitions.hex_dc.hex_b6.Def_semiprimeCounting

theorem solution (k n : ℕ) (hk : k % 2 = 1)
    (h : IsGapSemiprime k n) : n = 2 * (2 + k) := by
  obtain ⟨p, hp, hq, rfl⟩ := h
  have hp2 : 2 ≤ p := hp.two_le
  rcases hp.eq_two_or_odd with h2 | hodd
  · rw [h2]
  · have hk2 : (p + k) % 2 = 0 := by omega
    rcases hq.eq_two_or_odd with h2' | hodd'
    · omega
    · omega
