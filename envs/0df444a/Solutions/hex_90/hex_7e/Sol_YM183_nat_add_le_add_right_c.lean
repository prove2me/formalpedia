-- Prove2me | solution 1 for YM183.nat_add_le_add_right_c
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T02:42:06.491049+00:00
-- url     : https://prove2.me/submissions/d9f07afc-d31b-4f6d-9804-2a794abf9d5a

theorem solution (a b c : Nat) (h : a ≤ b) : a + c ≤ b + c := by
  induction c with
  | zero => exact h
  | succ k ih => exact Nat.succ_le_succ ih
