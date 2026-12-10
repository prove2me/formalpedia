-- Prove2me | solution 1 for YM188.my_zero_add
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T01:39:13.566875+00:00
-- url     : https://prove2.me/submissions/5ed14f3e-ee02-44d9-a263-f4d975463dd3

theorem solution : ∀ a : Nat, 0 + a = a
  | 0 => rfl
  | Nat.succ n => congrArg Nat.succ (solution n)
