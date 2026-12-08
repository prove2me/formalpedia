-- Prove2me | solution 1 for YM202.mul_le_mul_right_z
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-08T15:05:27.688481+00:00
-- url     : https://prove2.me/submissions/bc3bdbc4-3e5d-4495-be4a-1b8a61698a21


theorem solution {a b : Nat} (h : a <= b) (c : Nat) : a * c <= b * c := by
  first
  | omega
  | decide
  | grind
  | (exact Nat.mul_le_mul_left _ h)
  | (exact Nat.mul_le_mul_right _ h)
