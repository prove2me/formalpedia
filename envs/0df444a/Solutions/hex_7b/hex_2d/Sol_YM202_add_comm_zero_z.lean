-- Prove2me | solution 1 for YM202.add_comm_zero_z
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T13:29:28.464424+00:00
-- url     : https://prove2.me/submissions/a0f169af-362d-40f2-b757-9e1a587f5c4e

theorem solution (a : Nat) : 0 + a = a := by
  induction a with
  | zero => rfl
  | succ m ih => exact congrArg Nat.succ ih
