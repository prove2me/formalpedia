-- Prove2me | solution 1 for YM190.sub_le_sub_left_c
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T08:52:55.902547+00:00
-- url     : https://prove2.me/submissions/ee68b6ac-4739-41f3-8728-39e42d9ee392

import Theorems.hex_87.hex_16.Thm_YM190_le_trans_c

open YM190

theorem solution (k : Nat) {a b : Nat} (h : a ≤ b) : k - b ≤ k - a := by
  induction h with
  | refl => exact Nat.le.refl
  | @step m _ ih =>
    have hp : Nat.pred (k - m) ≤ k - m := by
      cases (k - m) with
      | zero => exact Nat.le.refl
      | succ r => exact Nat.le.step Nat.le.refl
    exact le_trans_c hp ih
