-- Prove2me | solution 1 for Airr_9NSB7N.my_pos_sub_one
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T12:04:54.658425+00:00
-- url     : https://prove2.me/submissions/8e4f8e6f-2a78-4a9b-b07d-a77677676fc6

theorem solution {m : Nat} (h : 4 <= m) : 0 < m - 1 := by
  cases m with
  | zero => exact False.elim (Nat.not_succ_le_zero 3 h)
  | succ a =>
    cases a with
    | zero => exact False.elim (Nat.not_succ_le_zero 2 (Nat.le_of_succ_le_succ h))
    | succ b => exact Nat.succ_pos b
