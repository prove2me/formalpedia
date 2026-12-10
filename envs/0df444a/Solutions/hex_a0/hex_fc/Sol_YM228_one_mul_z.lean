-- Prove2me | solution 1 for YM228.one_mul_z
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T23:19:22.611395+00:00
-- url     : https://prove2.me/submissions/a6c1fe74-8ee3-4859-bfa5-2596ba885b3d

theorem solution : ∀ a : Nat, 1 * a = a
  | 0 => rfl
  | a + 1 => congrArg Nat.succ (solution a)
