-- Prove2me | solution 1 for YM200.le_add_right_z
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T01:08:50.822578+00:00
-- url     : https://prove2.me/submissions/864fb9a6-d6db-48e7-9be3-f5d9459a85c4

theorem solution (a : Nat) : (k : Nat) -> a <= a + k
  | 0 => Nat.le.refl
  | Nat.succ k => Nat.le.step (solution a k)
