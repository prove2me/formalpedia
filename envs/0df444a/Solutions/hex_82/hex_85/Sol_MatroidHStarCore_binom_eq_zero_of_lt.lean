-- Prove2me | solution 1 for MatroidHStarCore.binom_eq_zero_of_lt
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T04:33:35.845541+00:00
-- url     : https://prove2.me/submissions/23cd2b31-f0f0-4ec7-8420-c2e5776af1c0

import Definitions.hex_27.hex_cd.Def_MatroidHStarCore_8JKS0W

open MatroidHStarCore

theorem solution : ∀ (m j : Nat), m < j → binom m j = 0 := by
  intro m
  induction m with
  | zero =>
    intro j hj
    cases j with
    | zero => omega
    | succ j => simp [binom]
  | succ m ih =>
    intro j hj
    cases j with
    | zero => omega
    | succ j =>
      simp only [binom]
      rw [ih j (by omega), ih (j+1) (by omega)]
