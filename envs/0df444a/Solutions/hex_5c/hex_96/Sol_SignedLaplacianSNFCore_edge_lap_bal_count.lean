-- Prove2me | solution 1 for SignedLaplacianSNFCore.edge_lap_bal_count
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T07:17:17.161844+00:00
-- url     : https://prove2.me/submissions/457cc4cb-1344-41c6-ac7d-f7c7e6ff0e06

theorem solution (n m : Nat) (hn : 2 <= n) (hmn : n - 1 <= m) :
    (n - 2) + 1 + (m + 1 - n) = m := by omega
