-- Prove2me | solution 1 for YM201.le_add_right_z
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T23:38:03.294638+00:00
-- url     : https://prove2.me/submissions/413b04d9-60ba-4ebf-8135-47b30b619bea

theorem solution (a : Nat) : (k : Nat) -> a <= a + k
  | 0 => Nat.le.refl
  | Nat.succ k => Nat.le.step (solution a k)
