-- Prove2me | solution 1 for DownwardClosedDelegationCore.binom_self
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T04:59:57.580909+00:00
-- url     : https://prove2.me/submissions/ae4a8162-778f-4485-8fbd-749d032891f1

import Definitions.hex_8f.hex_83.Def_DownwardClosedDelegationCore_84PR9Q
import Theorems.hex_84.hex_64.Thm_DownwardClosedDelegationCore_binom_gt_zero

open DownwardClosedDelegationCore

theorem solution (n : Nat) : binom n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold binom
    rw [ih, binom_gt_zero n (n + 1) (by omega)]
