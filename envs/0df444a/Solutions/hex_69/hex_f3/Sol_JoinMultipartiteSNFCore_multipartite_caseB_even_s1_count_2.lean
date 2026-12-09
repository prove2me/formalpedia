-- Prove2me | solution 2 for JoinMultipartiteSNFCore.multipartite_caseB_even_s1_count
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T03:16:00.955916+00:00
-- url     : https://prove2.me/submissions/6868e021-9b9f-4aa6-991b-90e06d52eb0c

theorem solution (N k r1 : Nat)
    (hk : k = r1 + 1) (hN : N ≥ r1 + 2) :
    (k - 1) + (N - 2 - r1 + 1) + 1 = N := by
  omega
