-- Prove2me | solution 1 for YM194Core.zero_add_c
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T12:55:17.619232+00:00
-- url     : https://prove2.me/submissions/5146a213-c32f-4d9e-8fcf-38ca8b4d9925

theorem solution : ∀ a : Nat, 0 + a = a
  | 0 => rfl
  | a + 1 => congrArg Nat.succ (solution a)
