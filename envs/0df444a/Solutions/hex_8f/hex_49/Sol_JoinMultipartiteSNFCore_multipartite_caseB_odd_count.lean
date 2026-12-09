-- Prove2me | solution 1 for JoinMultipartiteSNFCore.multipartite_caseB_odd_count
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-09T03:13:17.7694+00:00
-- url     : https://prove2.me/submissions/c607f5f9-8c54-468b-be79-6e4e6443d116


theorem solution (N k r1 s : Nat)
    (hk : k = r1 + s) (hs : s ≥ 1) (hN : N ≥ r1 + 2 * s) :
    k + (N - 2 * s - r1) + (s - 1) + 1 = N := by
  intros
  first | omega | decide | grind
#print axioms solution
