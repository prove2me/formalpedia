-- Prove2me | solution 1 for SkewTournamentSNFCore.paley_tourn_snf_count
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-08T21:03:17.317307+00:00
-- url     : https://prove2.me/submissions/87f821f5-8f4b-4cf4-80bd-d7aa5aa4f80a


theorem solution (k : Nat) : (2 * k + 2) + (2 * k) + 1 = 4 * k + 3 := by
  first | omega | (rw [Nat.pow_succ, Nat.mul_comm]) | grind
