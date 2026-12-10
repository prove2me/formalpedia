-- Prove2me | solution 1 for YM187.my_one_mul
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T02:31:14.405709+00:00
-- url     : https://prove2.me/submissions/e1a9e9f4-fe83-4cde-86a4-9d88efb732f9

theorem solution : ∀ a : Nat, 1 * a = a
  | 0 => rfl
  | a + 1 => congrArg Nat.succ (solution a)
