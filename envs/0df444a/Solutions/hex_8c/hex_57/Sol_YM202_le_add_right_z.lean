-- Prove2me | solution 1 for YM202.le_add_right_z
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T13:28:04.529303+00:00
-- url     : https://prove2.me/submissions/74b844f6-9a26-4489-a763-d81745446570

theorem solution (a k : Nat) : a <= a + k := by
  induction k with
  | zero => exact Nat.le.refl
  | succ m ih => exact Nat.le.step ih
