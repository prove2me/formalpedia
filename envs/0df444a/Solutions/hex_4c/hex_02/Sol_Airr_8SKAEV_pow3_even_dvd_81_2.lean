-- Prove2me | solution 2 for Airr_8SKAEV.pow3_even_dvd_81
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T20:50:15.701532+00:00
-- url     : https://prove2.me/submissions/ba318ba1-a7e6-4571-b676-2206f41775eb

import Definitions.hex_19.hex_22.Def_PaleyPeisertDistanceSNFCore_8SKAEV

open Airr_8SKAEV

theorem solution (s : Nat) (hs : s ≥ 2) : 81 ∣ 3 ^ (2 * s) := by
  have hsub : 2 * s = 4 + (2 * s - 4) := by omega
  rw [hsub, Nat.pow_add]
  exact ⟨3 ^ (2 * s - 4), rfl⟩
