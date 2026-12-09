-- Prove2me | solution 1 for Airr_9H3VM3.add_assoc_z
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T06:58:13.906348+00:00
-- url     : https://prove2.me/submissions/c61c4984-a5d1-46d6-b324-590699a3b9cf

theorem solution (a b c : Nat) : (a + b) + c = a + (b + c) := by
  induction c with
  | zero => rfl
  | succ k ih => exact congrArg (· + 1) ih
