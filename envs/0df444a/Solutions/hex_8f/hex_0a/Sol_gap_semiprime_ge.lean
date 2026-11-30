-- Prove2me | solution 1 for gap_semiprime_ge
-- status  : ACCEPTED   (prove)
-- author  : @mwm
-- created : 2026-11-27T16:17:08.884884+00:00
-- url     : https://prove2.me/submissions/5966af47-31fe-4b64-bb6e-98d345565666

import Mathlib
import Definitions.hex_94.hex_d9.Def_IsEdenicSemiprime
import Definitions.hex_5e.hex_45.Def_IsGapSemiprime
import Definitions.hex_12.hex_24.Def_IsCousinSemiprime
import Definitions.hex_dc.hex_b6.Def_semiprimeCounting

theorem solution (k n : ℕ) (h : IsGapSemiprime k n) : 2 * k + 4 ≤ n := by
  obtain ⟨p, hp, hq, rfl⟩ := h
  have hp2 : 2 ≤ p := hp.two_le
  have h1 : 2 * (2 + k) ≤ p * (p + k) := Nat.mul_le_mul (by omega) (by omega)
  rw [show 2 * k + 4 = 2 * (2 + k) from by ring]
  exact h1
