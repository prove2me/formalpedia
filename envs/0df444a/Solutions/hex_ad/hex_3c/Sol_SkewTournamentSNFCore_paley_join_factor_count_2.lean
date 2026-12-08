-- Prove2me | solution 2 for SkewTournamentSNFCore.paley_join_factor_count
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T21:11:57.125918+00:00
-- url     : https://prove2.me/submissions/4ac2506a-2a9d-4d6c-ace5-3fe895a58bbf

theorem solution (a b : Nat) :
    (2 * a + 2 * b + 4) + (2 * a) + (2 * b) + 2 = (4 * a + 3) + (4 * b + 3) := by omega
