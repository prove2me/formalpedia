-- Prove2me | solution 1 for Airr_8S8VR8.succ_le_add_succ_z
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T09:20:13.060786+00:00
-- url     : https://prove2.me/submissions/2edbdb81-ac20-4c64-a8bf-ad6675e58623

theorem solution (a k : Nat) : Nat.succ a ≤ a + Nat.succ k := by
  induction k with
  | zero => exact Nat.le.refl
  | succ m ih => exact Nat.le.step ih
