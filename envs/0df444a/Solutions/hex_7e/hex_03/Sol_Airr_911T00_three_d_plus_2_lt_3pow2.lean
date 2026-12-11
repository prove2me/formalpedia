-- Prove2me | solution 1 for Airr_911T00.three_d_plus_2_lt_3pow2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T01:44:08.062094+00:00
-- url     : https://prove2.me/submissions/8507f49a-c8a6-4cda-8b0d-474a6f11f49d

import Mathlib.Tactic

theorem solution (d : Nat) (hd : 2 ≤ d) : 3 * d + 2 < 2 ^ d * 3 := by
  induction d, hd using Nat.le_induction with
  | base => norm_num
  | succ n hn ih => rw [pow_succ]; omega
