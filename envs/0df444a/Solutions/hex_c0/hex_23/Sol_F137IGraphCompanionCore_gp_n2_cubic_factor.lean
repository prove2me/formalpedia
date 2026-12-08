-- Prove2me | solution 1 for F137IGraphCompanionCore.gp_n2_cubic_factor
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-08T15:05:32.255068+00:00
-- url     : https://prove2.me/submissions/8b9bd220-3cc6-4c18-9b54-015a6d1b1005


theorem solution (z : Int) :
    (z - 2) * (z * z - z - 7) = z * (z * z) - 3 * (z * z) - 5 * z + 14 := by
  first
  | omega
  | decide
  | grind
  | (exact Nat.mul_le_mul_left _ h)
  | (exact Nat.mul_le_mul_right _ h)
