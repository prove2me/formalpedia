-- Prove2me | solution 1 for Airr_9SJV2G.CliffordOddLocaliser.binom_gt
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T09:39:59.342388+00:00
-- url     : https://prove2.me/submissions/0047f832-f9c6-41b4-8db0-12ee8be96122

import Definitions.hex_08.hex_39.Def_CliffordOddLocaliser_9SJV2G

open Airr_9SJV2G.CliffordOddLocaliser Airr_9SJV2G.CliffordOddLocaliser.GInt Airr_9SJV2G CliffordOddLocaliser GInt

theorem solution (n k : Nat) (h : k > n) : binom n k = 0 := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => omega
    | succ k' => rfl
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k' =>
      simp [binom, ih k' (by omega), ih (k' + 1) (by omega)]
