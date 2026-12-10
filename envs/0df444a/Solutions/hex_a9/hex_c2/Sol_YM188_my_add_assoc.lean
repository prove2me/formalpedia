-- Prove2me | solution 1 for YM188.my_add_assoc
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T01:39:47.112931+00:00
-- url     : https://prove2.me/submissions/14b7042c-e2b2-48a2-b34c-6eb762dd16c9

theorem solution (a b : Nat) : ∀ c : Nat, (a + b) + c = a + (b + c)
  | 0 => rfl
  | Nat.succ n => congrArg Nat.succ (solution a b n)
