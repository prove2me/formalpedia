-- Prove2me | solution 1 for YM202.thm1_su10_beats_dk_barrier
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-08T15:05:22.871277+00:00
-- url     : https://prove2.me/submissions/4a400a11-2a97-444c-8f37-0950378e2ccb


theorem solution : 4000 * 2500 < 407 * 24649 := by
  first
  | omega
  | decide
  | grind
  | (exact Nat.mul_le_mul_left _ h)
  | (exact Nat.mul_le_mul_right _ h)
