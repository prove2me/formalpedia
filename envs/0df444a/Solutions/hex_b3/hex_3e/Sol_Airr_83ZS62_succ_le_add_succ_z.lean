-- Prove2me | solution 1 for Airr_83ZS62.succ_le_add_succ_z
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T09:37:22.417486+00:00
-- url     : https://prove2.me/submissions/5f4671f6-5f87-4945-ba8e-9a8867f19a32

theorem solution (a k : Nat) : Nat.succ a ≤ a + Nat.succ k := by
  induction k with
  | zero => exact Nat.le.refl
  | succ m ih => exact Nat.le.step ih
