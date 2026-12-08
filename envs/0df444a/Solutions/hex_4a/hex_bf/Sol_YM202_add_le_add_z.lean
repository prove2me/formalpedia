-- Prove2me | solution 1 for YM202.add_le_add_z
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-08T15:05:29.331638+00:00
-- url     : https://prove2.me/submissions/556f9b8c-5a76-411f-acf2-7d5d53ab2afe


theorem solution {a b c d : Nat} (h1 : a <= b) (h2 : c <= d) : a + c <= b + d := by
  first
  | omega
  | decide
  | grind
  | (exact Nat.mul_le_mul_left _ h)
  | (exact Nat.mul_le_mul_right _ h)
