-- Prove2me | solution 1 for F137IGraphCompanionCore.unit_spoke_dim_balance
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-08T15:05:24.48297+00:00
-- url     : https://prove2.me/submissions/e85d6996-b640-4521-b2ec-0579814b8dc0


theorem solution (n : Nat) : n + n = 2 * n := by
  first
  | omega
  | decide
  | grind
  | (exact Nat.mul_le_mul_left _ h)
  | (exact Nat.mul_le_mul_right _ h)
