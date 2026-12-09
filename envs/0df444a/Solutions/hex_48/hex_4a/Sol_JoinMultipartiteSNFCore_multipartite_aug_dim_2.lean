-- Prove2me | solution 2 for JoinMultipartiteSNFCore.multipartite_aug_dim
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T03:14:42.877524+00:00
-- url     : https://prove2.me/submissions/3f00d7b4-475a-4635-af2d-50801ff11d8b

theorem solution (N k r1 t : Nat) (hk : k = r1 + t) (hN : N ≥ r1 + 2 * t) :
    k + (N - 2 * t - r1) + (t + 1) = N + 1 := by
  omega
