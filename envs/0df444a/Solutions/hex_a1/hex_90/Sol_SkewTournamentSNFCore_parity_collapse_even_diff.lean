-- Prove2me | solution 1 for SkewTournamentSNFCore.parity_collapse_even_diff
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-08T21:03:12.67541+00:00
-- url     : https://prove2.me/submissions/83b4578a-50e4-480c-a19a-c98e3543bcd4


theorem solution (a b : Nat) : (2 * a + (2 * b + 1) - 1) % 2 = 0 := by
  first | omega | (rw [Nat.pow_succ, Nat.mul_comm]) | grind
