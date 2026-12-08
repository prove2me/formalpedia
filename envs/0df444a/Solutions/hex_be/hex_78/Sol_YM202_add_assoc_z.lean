-- Prove2me | solution 1 for YM202.add_assoc_z
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T13:29:09.416213+00:00
-- url     : https://prove2.me/submissions/616c0e8a-3e7d-4727-9d62-5b837dab83d5

theorem solution (a b c : Nat) : (a + b) + c = a + (b + c) := by
  induction c with
  | zero => rfl
  | succ m ih => exact congrArg Nat.succ ih
