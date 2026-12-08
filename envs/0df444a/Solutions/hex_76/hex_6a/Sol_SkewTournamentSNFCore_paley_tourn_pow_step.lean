-- Prove2me | solution 1 for SkewTournamentSNFCore.paley_tourn_pow_step
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-08T21:03:02.833702+00:00
-- url     : https://prove2.me/submissions/96f2121d-c3e3-44b4-b5ca-ba163aefe2cf


theorem solution (q k : Nat) : q * q ^ (2 * k) = q ^ (2 * k + 1) := by
  first | omega | (rw [Nat.pow_succ, Nat.mul_comm]) | grind
