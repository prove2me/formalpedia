-- Prove2me | solution 2 for JoinMultipartiteSNFCore.multipartite_caseA_even_count
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T03:15:16.089731+00:00
-- url     : https://prove2.me/submissions/df6ef160-68ec-43ab-9268-f99d3b716225

theorem solution (N k r1 r2 s : Nat)
    (hk : k = r1 + r2 + s) (hr2 : r2 ≥ 1) (hN : N ≥ r1 + 2 * (r2 + s)) :
    (k - 1) + (N - 2 * (r2 + s) - r1 + 2) + s + (r2 - 1) = N := by
  omega
