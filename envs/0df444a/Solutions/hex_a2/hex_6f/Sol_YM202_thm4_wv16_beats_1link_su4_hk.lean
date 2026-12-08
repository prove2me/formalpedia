-- Prove2me | solution 1 for YM202.thm4_wv16_beats_1link_su4_hk
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-08T15:05:40.017487+00:00
-- url     : https://prove2.me/submissions/34a6df04-0cda-4c57-ad28-4f9fb86c3d34


theorem solution :
    10000 < 8 * 243 + 112 * 88 ∧
    (8 * 243 * 1000 + 28 * (2000 + 1146) * 88) < 10000 * 1000 := by
  first
  | omega
  | decide
  | grind
  | (exact Nat.mul_le_mul_left _ h)
  | (exact Nat.mul_le_mul_right _ h)
