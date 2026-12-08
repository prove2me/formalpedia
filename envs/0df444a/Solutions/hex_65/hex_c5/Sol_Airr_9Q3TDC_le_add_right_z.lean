-- Prove2me | solution 1 for Airr_9Q3TDC.le_add_right_z
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T16:56:13.000601+00:00
-- url     : https://prove2.me/submissions/f4249735-821c-4172-8fa9-70c1ff7fd010

theorem solution (a k : Nat) : a ≤ a + k := by
  induction k with
  | zero => exact Nat.le.refl
  | succ m ih => exact Nat.le.step ih
