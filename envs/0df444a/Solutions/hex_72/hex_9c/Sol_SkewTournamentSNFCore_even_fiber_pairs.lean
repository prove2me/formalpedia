-- Prove2me | solution 1 for SkewTournamentSNFCore.even_fiber_pairs
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-08T21:03:00.186179+00:00
-- url     : https://prove2.me/submissions/4bc55700-ea25-4a27-98c1-ddbc12b99360


theorem solution (N r : Nat) : N + 2 * r = N + r + r := by
  first | omega | (rw [Nat.pow_succ, Nat.mul_comm]) | grind
