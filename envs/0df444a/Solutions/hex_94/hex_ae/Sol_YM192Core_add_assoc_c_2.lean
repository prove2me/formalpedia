-- Prove2me | solution 2 for YM192Core.add_assoc_c
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T18:39:48.335086+00:00
-- url     : https://prove2.me/submissions/624ecc3c-5050-4361-b39d-22a2d4912dc9

theorem solution (a b : Nat) : ∀ c : Nat, (a + b) + c = a + (b + c)
  | 0 => rfl
  | c + 1 => congrArg Nat.succ (solution a b c)
