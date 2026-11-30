-- Prove2me | solution 1 for gap_semiprime_semiprime
-- status  : ACCEPTED   (prove)
-- author  : @mwm
-- created : 2026-11-27T16:17:31.927626+00:00
-- url     : https://prove2.me/submissions/7a89c47b-7736-4d30-accf-de3a2f33773a

import Mathlib
import Definitions.hex_94.hex_d9.Def_IsEdenicSemiprime
import Definitions.hex_5e.hex_45.Def_IsGapSemiprime
import Definitions.hex_12.hex_24.Def_IsCousinSemiprime
import Definitions.hex_dc.hex_b6.Def_semiprimeCounting

theorem solution (k n : ℕ) (h : IsGapSemiprime k n) :
    Nat.IsSemiprime n := by
  obtain ⟨p, hp, hq, rfl⟩ := h
  exact hp.mul_isAlmostPrime_two hq
