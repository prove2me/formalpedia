-- Prove2me | solution 1 for Airr_9AJRYP.le_add_right_z
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T11:17:27.029028+00:00
-- url     : https://prove2.me/submissions/c09ef0e3-9b71-4616-8b00-138711a51dee

theorem solution (a b : Nat) : a ≤ a + b := by
  induction b with
  | zero => exact Nat.le.refl
  | succ k ih => exact Nat.le.step ih
