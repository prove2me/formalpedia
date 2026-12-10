-- Prove2me | solution 1 for YM188.my_succ_add
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T01:39:30.241875+00:00
-- url     : https://prove2.me/submissions/8a62c61b-55da-4cf3-882e-8e91df52e40d

theorem solution (a : Nat) : ∀ b : Nat, Nat.succ a + b = Nat.succ (a + b)
  | 0 => rfl
  | Nat.succ n => congrArg Nat.succ (solution a n)
