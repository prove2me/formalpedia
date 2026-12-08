-- Prove2me | solution 1 for Airr_9AJRYP.add_le_add_right_z
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T11:22:19.165049+00:00
-- url     : https://prove2.me/submissions/934f7c51-cb33-4c36-b834-2a9547b7383d

theorem solution {a b : Nat} (h : a ≤ b) (c : Nat) : a + c ≤ b + c := by
  induction c with
  | zero => exact h
  | succ k ih => exact Nat.succ_le_succ ih
