-- Prove2me | solution 1 for Airr_8S8VR8.le_add_right_z
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T09:19:45.170829+00:00
-- url     : https://prove2.me/submissions/48d0be81-1c1c-4031-ad1b-0287e57dafb8

theorem solution (a k : Nat) : a ≤ a + k := by
  induction k with
  | zero => exact Nat.le.refl
  | succ m ih => exact Nat.le.step ih
