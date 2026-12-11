-- Prove2me | solution 1 for YM190.add_assoc_c
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T08:46:54.62482+00:00
-- url     : https://prove2.me/submissions/2152d349-c796-48db-999b-298a7fe68b3d

theorem solution (a b c : Nat) : a + b + c = a + (b + c) := by
  induction c with
  | zero => rfl
  | succ k ih => exact congrArg Nat.succ ih
