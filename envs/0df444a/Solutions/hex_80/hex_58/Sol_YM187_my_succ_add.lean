-- Prove2me | solution 1 for YM187.my_succ_add
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T02:29:51.376676+00:00
-- url     : https://prove2.me/submissions/895cfa23-4f9c-4498-827f-bd603a456229

theorem solution : ∀ a b : Nat, (a + 1) + b = (a + b) + 1
  | _, 0 => rfl
  | a, b + 1 => congrArg Nat.succ (solution a b)
