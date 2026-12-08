-- Prove2me | solution 1 for Airr_9Q3TDC.succ_le_add_succ_z
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T16:56:47.762249+00:00
-- url     : https://prove2.me/submissions/7e691381-4c5e-4d02-b2fe-68fffd203a3b

theorem solution (a k : Nat) : Nat.succ a ≤ a + Nat.succ k := by
  induction k with
  | zero => exact Nat.le.refl
  | succ m ih => exact Nat.le.step ih
