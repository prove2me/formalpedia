-- Prove2me | solution 2 for Airr_911T00.hyp_path_kmax_lt_N
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T01:47:00.167227+00:00
-- url     : https://prove2.me/submissions/8abc6708-ef99-472a-ae85-d8c3ab6d7567

import Mathlib.Tactic

theorem solution (d n : Nat) (hd : 2 ≤ d) (hn : 3 ≤ n) : 3 * d + 2 < 2 ^ d * n := by
  have h : 3 * d + 2 < 2 ^ d * 3 := by
    induction d, hd using Nat.le_induction with
    | base => norm_num
    | succ k hk ih => rw [pow_succ]; omega
  calc 3 * d + 2 < 2 ^ d * 3 := h
    _ ≤ 2 ^ d * n := Nat.mul_le_mul_left _ hn
