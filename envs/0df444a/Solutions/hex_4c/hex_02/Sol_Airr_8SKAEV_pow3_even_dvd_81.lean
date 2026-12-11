-- Prove2me | solution 1 for Airr_8SKAEV.pow3_even_dvd_81
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T20:49:36.707549+00:00
-- url     : https://prove2.me/submissions/dfae81b9-ea37-4d8c-9189-e91593d227d9

import Mathlib
import Definitions.hex_19.hex_22.Def_PaleyPeisertDistanceSNFCore_8SKAEV

open Airr_8SKAEV

theorem solution (s : Nat) (hs : s ≥ 2) : 81 ∣ 3 ^ (2 * s) := by
  obtain ⟨k, rfl⟩ : ∃ k, s = k + 2 := ⟨s-2, by omega⟩
  exact ⟨3 ^ (2*k), by ring⟩
