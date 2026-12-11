-- Prove2me | solution 1 for Airr_8SKAEV.pow3_even_dvd_9
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T20:49:03.736341+00:00
-- url     : https://prove2.me/submissions/18322870-3ab1-457d-a7ba-70266161267c

import Mathlib
import Definitions.hex_19.hex_22.Def_PaleyPeisertDistanceSNFCore_8SKAEV

open Airr_8SKAEV

theorem solution (s : Nat) (hs : s ≥ 1) : 9 ∣ 3 ^ (2 * s) := by
  obtain ⟨k, rfl⟩ : ∃ k, s = k + 1 := ⟨s-1, by omega⟩
  exact ⟨3 ^ (2*k), by ring⟩
