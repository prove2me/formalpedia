-- Prove2me | solution 1 for YM187.my_zero_add
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T02:29:18.080597+00:00
-- url     : https://prove2.me/submissions/9f025592-e788-4bbe-a895-9fcf524eaec1

theorem solution : ∀ a : Nat, 0 + a = a
  | 0 => rfl
  | a + 1 => congrArg Nat.succ (solution a)
