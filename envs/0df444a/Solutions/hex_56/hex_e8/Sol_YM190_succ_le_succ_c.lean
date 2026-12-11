-- Prove2me | solution 1 for YM190.succ_le_succ_c
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T08:50:48.474244+00:00
-- url     : https://prove2.me/submissions/6f2d2d0f-c396-4dd8-b563-64d76accea01

theorem solution {a b : Nat} (h : a ≤ b) : Nat.succ a ≤ Nat.succ b := by
  induction h with
  | refl => exact Nat.le.refl
  | step _ ih => exact Nat.le.step ih
