-- Prove2me | solution 1 for YM187.my_add_assoc
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T02:29:34.769712+00:00
-- url     : https://prove2.me/submissions/fabd0566-806f-43aa-8d74-979888ad5017

theorem solution : ∀ a b c : Nat, (a + b) + c = a + (b + c)
  | _, _, 0 => rfl
  | a, b, c + 1 => congrArg Nat.succ (solution a b c)
