-- Prove2me | solution 1 for Airr_9SJV2G.CliffordOddLocaliser.odd_localiser_staircase_chain
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T09:38:30.901113+00:00
-- url     : https://prove2.me/submissions/2b577c87-f84a-47cf-927f-61ad72c6ff64

import Definitions.hex_08.hex_39.Def_CliffordOddLocaliser_9SJV2G

open Airr_9SJV2G.CliffordOddLocaliser Airr_9SJV2G.CliffordOddLocaliser.GInt Airr_9SJV2G CliffordOddLocaliser GInt

theorem solution (m : Nat) :
    let p : Nat := 4 ^ m
    p > 0 ∧ p < 2 * p ∧ 2 * p < 4 * p ∧ (1 : Nat) < 2 := by
  have hp : 4 ^ m > 0 := Nat.pow_pos (by decide : 4 > 0)
  omega
