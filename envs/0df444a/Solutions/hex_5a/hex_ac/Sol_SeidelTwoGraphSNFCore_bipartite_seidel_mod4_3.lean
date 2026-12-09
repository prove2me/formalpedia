-- Prove2me | solution 1 for SeidelTwoGraphSNFCore.bipartite_seidel_mod4_3
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T23:55:25.701312+00:00
-- url     : https://prove2.me/submissions/199fca31-239b-4a13-8477-13725cb99d32

theorem solution (k : Nat) :
    ((4 * k + 3) - 1) % 4 = 2 := by
  omega
