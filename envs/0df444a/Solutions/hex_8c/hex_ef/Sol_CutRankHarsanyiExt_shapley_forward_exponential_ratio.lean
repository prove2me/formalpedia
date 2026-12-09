-- Prove2me | solution 1 for CutRankHarsanyiExt.shapley_forward_exponential_ratio
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T12:01:32.408068+00:00
-- url     : https://prove2.me/submissions/9b256977-457c-4910-991c-a90246a0833e

import Definitions.hex_eb.hex_cb.Def_CutRankHarsanyiExt_94TSDS

open CutRankHarsanyiExt CutRankHarsanyiExt.ZPhi

theorem solution (N : Nat) :
    2 ^ N * 2 ^ N = 4 ^ N := by
  induction N with
  | zero => rfl
  | succ k ih =>
    rw [Nat.pow_succ, Nat.pow_succ]
    have hrearr : 2 ^ k * 2 * (2 ^ k * 2) = (2 ^ k * 2 ^ k) * 4 := by
      rw [Nat.mul_assoc (2 ^ k) 2 (2 ^ k * 2),
          ← Nat.mul_assoc 2 (2 ^ k) 2,
          Nat.mul_comm 2 (2 ^ k),
          Nat.mul_assoc (2 ^ k) 2 2,
          ← Nat.mul_assoc (2 ^ k) (2 ^ k) (2 * 2)]
    rw [hrearr, ih]
