-- Prove2me | solution 1 for UnitaryCayleySNFCore.t11_2p_rank_split
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T05:59:38.110951+00:00
-- url     : https://prove2.me/submissions/4ff1c9c6-6b96-4ff5-98c1-4d225d16ea6e

theorem solution (p : Nat) (hp : p >= 5) :
    2 + (p - 3) + 2 + (p - 1) = 2 * p := by omega
