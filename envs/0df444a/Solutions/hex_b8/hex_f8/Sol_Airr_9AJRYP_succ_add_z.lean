-- Prove2me | solution 1 for Airr_9AJRYP.succ_add_z
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T11:07:29.218214+00:00
-- url     : https://prove2.me/submissions/385b278b-4638-4a0c-888f-3b0945232463

theorem solution (a b : Nat) : (a + 1) + b = (a + b) + 1 := by
  induction b with
  | zero => rfl
  | succ m ihm => exact congrArg (· + 1) ihm
