-- Prove2me | solution 1 for Airr_9AJRYP.add_assoc_z
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T11:12:25.85216+00:00
-- url     : https://prove2.me/submissions/0e7ba11e-9baf-4106-88fa-f41a65c472ea

theorem solution (a b c : Nat) : (a + b) + c = a + (b + c) := by
  induction c with
  | zero => rfl
  | succ k ih => exact congrArg (· + 1) ih
