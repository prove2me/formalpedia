-- Prove2me | solution 1 for SkewTournamentSNFCore.paley_tourn_qs_even
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-08T21:03:22.697222+00:00
-- url     : https://prove2.me/submissions/20869161-b0c4-43f4-8d8f-85825956537e


theorem solution (k : Nat) : (2 * k) % 2 = 0 := by
  first | omega | (rw [Nat.pow_succ, Nat.mul_comm]) | grind
