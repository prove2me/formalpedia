-- Prove2me | solution 1 for YM195.add_assoc_z
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T15:19:16.838487+00:00
-- url     : https://prove2.me/submissions/79ef2393-441d-4560-99e4-7ef3278b582c

theorem solution (a b c : Nat) : (a + b) + c = a + (b + c) := by
  induction c with
  | zero => rfl
  | succ k ih => exact congrArg Nat.succ ih
