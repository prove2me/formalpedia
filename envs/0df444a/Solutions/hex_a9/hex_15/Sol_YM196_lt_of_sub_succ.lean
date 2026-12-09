-- Prove2me | solution 1 for YM196.lt_of_sub_succ
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T16:25:47.928176+00:00
-- url     : https://prove2.me/submissions/f17c831b-faad-4f52-ba2d-8910d1c9266b

theorem solution (a b k : Nat) (h : a + Nat.succ k = b) : a < b := by
  cases h
  induction k with
  | zero => exact Nat.lt_succ_self a
  | succ m ih => exact Nat.lt_trans ih (Nat.lt_succ_self (a + Nat.succ m))
