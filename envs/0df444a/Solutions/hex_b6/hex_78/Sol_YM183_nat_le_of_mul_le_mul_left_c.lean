-- Prove2me | solution 1 for YM183.nat_le_of_mul_le_mul_left_c
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T02:42:53.273862+00:00
-- url     : https://prove2.me/submissions/e3859ff4-5553-43b8-899b-fe23c9c35250

theorem solution (d a b : Nat) (hd : 0 < d) (h : d * a ≤ d * b) : a ≤ b := by
  exact Nat.le_of_mul_le_mul_left h hd
