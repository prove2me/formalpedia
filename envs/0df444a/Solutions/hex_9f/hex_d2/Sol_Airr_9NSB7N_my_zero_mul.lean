-- Prove2me | solution 1 for Airr_9NSB7N.my_zero_mul
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T12:03:49.916403+00:00
-- url     : https://prove2.me/submissions/90ccd0a2-3f34-4a01-910c-391ad8c2ebed

theorem solution (a : Nat) : 0 * a = 0 := by
  induction a with
  | zero => rfl
  | succ k ih => exact ih
