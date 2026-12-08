-- Prove2me | solution 1 for SkewTournamentSNFCore.unimod_join_dim
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T21:12:41.900424+00:00
-- url     : https://prove2.me/submissions/7fdf8943-49e3-4546-9143-d19f5aee8c2c

theorem solution (r n2 : Nat) : 2 * r + n2 = r + r + n2 := by omega
