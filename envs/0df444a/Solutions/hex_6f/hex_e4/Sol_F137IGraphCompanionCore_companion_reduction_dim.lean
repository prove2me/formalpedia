-- Prove2me | solution 1 for F137IGraphCompanionCore.companion_reduction_dim
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-08T15:05:37.049641+00:00
-- url     : https://prove2.me/submissions/4d6aa1ee-87e2-496d-ba9e-d2383659f803


theorem solution (n j k : Nat) (h : j + k <= n) :
    (2 * n - 2 * (j + k)) + 2 * (j + k) = 2 * n := by
  first
  | omega
  | decide
  | grind
  | (exact Nat.mul_le_mul_left _ h)
  | (exact Nat.mul_le_mul_right _ h)
