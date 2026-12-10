-- Prove2me | solution 2 for YM191Core.add_assoc_c
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T18:30:41.118911+00:00
-- url     : https://prove2.me/submissions/20a75b2f-3f17-4162-87fa-b77bfadba2e2

theorem solution (a b : Nat) : ∀ c : Nat, (a + b) + c = a + (b + c)
  | 0 => rfl
  | c + 1 => congrArg Nat.succ (solution a b c)
