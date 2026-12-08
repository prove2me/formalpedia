-- Prove2me | solution 1 for YM198.lt_of_sub_succ
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T21:17:58.670551+00:00
-- url     : https://prove2.me/submissions/263824a9-062b-4383-82a2-886320537e58

theorem solution (a b k : Nat) (h : a + Nat.succ k = b) : a < b := by
  cases h
  induction k with
  | zero => exact Nat.lt_succ_self a
  | succ m ih => exact Nat.lt_trans ih (Nat.lt_succ_self (a + Nat.succ m))
