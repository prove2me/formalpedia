-- Prove2me | solution 2 for SkewTournamentSNFCore.parity_collapse_even_diff
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T21:06:39.315496+00:00
-- url     : https://prove2.me/submissions/cf30d7cd-f369-4aca-a2fe-d40dc53e83b1

theorem solution (a b : Nat) : (2 * a + (2 * b + 1) - 1) % 2 = 0 := by omega
