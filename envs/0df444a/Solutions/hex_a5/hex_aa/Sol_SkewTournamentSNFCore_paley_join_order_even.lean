-- Prove2me | solution 1 for SkewTournamentSNFCore.paley_join_order_even
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-08T21:03:14.990206+00:00
-- url     : https://prove2.me/submissions/eb12bf57-5e95-48cb-857a-d587c4877f29


theorem solution (a b : Nat) : ((4 * a + 3) + (4 * b + 3)) % 2 = 0 := by
  first | omega | (rw [Nat.pow_succ, Nat.mul_comm]) | grind
