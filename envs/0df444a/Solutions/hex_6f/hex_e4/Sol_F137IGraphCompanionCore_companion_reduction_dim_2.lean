-- Prove2me | solution 2 for F137IGraphCompanionCore.companion_reduction_dim
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T15:09:13.883081+00:00
-- url     : https://prove2.me/submissions/110d032a-88ec-47e7-8eea-c1a4b03f9275

theorem solution (n j k : Nat) (h : j + k <= n) :
    (2 * n - 2 * (j + k)) + 2 * (j + k) = 2 * n := by omega
