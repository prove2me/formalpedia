-- Prove2me | solution 1 for Airr_9Q3TDC.succ_le_succ_z
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T16:56:28.574522+00:00
-- url     : https://prove2.me/submissions/8bde0438-7232-41e8-a527-8443b2aa7d26

theorem solution {a b : Nat} (h : a ≤ b) : Nat.succ a ≤ Nat.succ b := by
  induction h with
  | refl => exact Nat.le.refl
  | step _ ih => exact Nat.le.step ih
