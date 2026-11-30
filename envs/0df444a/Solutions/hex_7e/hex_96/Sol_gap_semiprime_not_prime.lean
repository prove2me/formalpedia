-- Prove2me | solution 1 for gap_semiprime_not_prime
-- status  : ACCEPTED   (prove)
-- author  : @mwm
-- created : 2026-11-27T16:18:09.572704+00:00
-- url     : https://prove2.me/submissions/de2821f6-39cb-4ad3-bfb9-43ab9675a711

import Mathlib
import Definitions.hex_94.hex_d9.Def_IsEdenicSemiprime
import Definitions.hex_5e.hex_45.Def_IsGapSemiprime
import Definitions.hex_12.hex_24.Def_IsCousinSemiprime
import Definitions.hex_dc.hex_b6.Def_semiprimeCounting

theorem solution (k n : ℕ) (h : IsGapSemiprime k n) : ¬n.Prime := by
  obtain ⟨p, hp, hq, rfl⟩ := h
  have hp2 : 2 ≤ p := hp.two_le
  exact Nat.not_prime_mul hp.ne_one (by omega)
