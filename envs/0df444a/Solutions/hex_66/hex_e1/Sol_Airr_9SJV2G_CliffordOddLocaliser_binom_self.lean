-- Prove2me | solution 1 for Airr_9SJV2G.CliffordOddLocaliser.binom_self
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T09:40:10.998889+00:00
-- url     : https://prove2.me/submissions/27a5c53f-f81c-47f7-ac61-99259823dc90

import Definitions.hex_08.hex_39.Def_CliffordOddLocaliser_9SJV2G
import Theorems.hex_80.hex_6c.Thm_Airr_9SJV2G_CliffordOddLocaliser_binom_gt

open Airr_9SJV2G.CliffordOddLocaliser Airr_9SJV2G.CliffordOddLocaliser.GInt Airr_9SJV2G CliffordOddLocaliser GInt

theorem solution (n : Nat) : binom n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp [binom, ih, binom_gt n (n + 1) (by omega)]
