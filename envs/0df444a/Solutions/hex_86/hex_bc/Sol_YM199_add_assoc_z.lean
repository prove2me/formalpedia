-- Prove2me | solution 1 for YM199.add_assoc_z
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T11:21:43.972751+00:00
-- url     : https://prove2.me/submissions/ae8d90ba-20a5-4bc8-903f-1ea5e70f0806

theorem solution (a b : Nat) : (c : Nat) -> (a + b) + c = a + (b + c)
  | 0 => rfl
  | Nat.succ c => congrArg Nat.succ (solution a b c)
