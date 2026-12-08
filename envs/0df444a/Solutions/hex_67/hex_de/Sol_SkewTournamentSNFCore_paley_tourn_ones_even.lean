-- Prove2me | solution 1 for SkewTournamentSNFCore.paley_tourn_ones_even
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-08T21:02:57.845478+00:00
-- url     : https://prove2.me/submissions/3c0924e7-2ff3-4639-af57-ab3c6696edb4


theorem solution (k : Nat) : (2 * k + 2) % 2 = 0 := by
  first | omega | (rw [Nat.pow_succ, Nat.mul_comm]) | grind
