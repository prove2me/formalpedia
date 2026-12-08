-- Prove2me | solution 2 for SkewTournamentSNFCore.paley_join_order_even
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T21:11:45.732746+00:00
-- url     : https://prove2.me/submissions/0fa40b1c-8847-469f-a55b-49220663ffd3

theorem solution (a b : Nat) : ((4 * a + 3) + (4 * b + 3)) % 2 = 0 := by omega
