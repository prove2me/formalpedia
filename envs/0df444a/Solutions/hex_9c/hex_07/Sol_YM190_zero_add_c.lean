-- Prove2me | solution 1 for YM190.zero_add_c
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T08:47:17.187963+00:00
-- url     : https://prove2.me/submissions/f41eaa50-db4b-4b2e-97e7-7a3bd26e4295

theorem solution (a : Nat) : 0 + a = a := by
  induction a with
  | zero => rfl
  | succ k ih => exact congrArg Nat.succ ih
