-- Prove2me | solution 1 for Airr_9DVAC2.mul2_add_four
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T12:45:46.955303+00:00
-- url     : https://prove2.me/submissions/bc3a0539-f601-48bf-98e1-a54294d87390

theorem solution (e : Nat) : 4 + 2 * e = 2 * (2 + e) := by
  induction e with
  | zero => rfl
  | succ k ih => exact congrArg (fun x => Nat.succ (Nat.succ x)) ih
