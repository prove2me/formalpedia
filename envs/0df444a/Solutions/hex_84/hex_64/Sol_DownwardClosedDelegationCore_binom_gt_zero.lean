-- Prove2me | solution 1 for DownwardClosedDelegationCore.binom_gt_zero
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T04:59:41.065001+00:00
-- url     : https://prove2.me/submissions/4eee4210-82e1-4521-943b-77e5c946c16a

import Definitions.hex_8f.hex_83.Def_DownwardClosedDelegationCore_84PR9Q

open DownwardClosedDelegationCore

theorem solution (n k : Nat) (h : n < k) : binom n k = 0 := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => omega
    | succ k' => rfl
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k' =>
      unfold binom
      rw [ih k' (by omega), ih (k' + 1) (by omega)]
