-- Prove2me | solution 1 for SeidelTwoGraphSNFCore.multipartite_seidel_count
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T23:54:35.290014+00:00
-- url     : https://prove2.me/submissions/a6a32d04-c10d-4b3f-b66d-79d4a220d824

theorem solution (N k : Nat) (hk : k ≥ 2) (hN : N ≥ k) :
    (N - k + 1) + (k - 2) + 1 = N := by
  omega
