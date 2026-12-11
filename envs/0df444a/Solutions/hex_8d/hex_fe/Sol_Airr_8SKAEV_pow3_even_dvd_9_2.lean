-- Prove2me | solution 2 for Airr_8SKAEV.pow3_even_dvd_9
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T20:50:27.20538+00:00
-- url     : https://prove2.me/submissions/9529e826-7716-480e-b2a7-42b1abe20abb

import Definitions.hex_19.hex_22.Def_PaleyPeisertDistanceSNFCore_8SKAEV

open Airr_8SKAEV

theorem solution (s : Nat) (hs : s ≥ 1) : 9 ∣ 3 ^ (2 * s) := by
  have hsub : 2 * s = 2 + (2 * s - 2) := by omega
  rw [hsub, Nat.pow_add]
  exact ⟨3 ^ (2 * s - 2), rfl⟩
