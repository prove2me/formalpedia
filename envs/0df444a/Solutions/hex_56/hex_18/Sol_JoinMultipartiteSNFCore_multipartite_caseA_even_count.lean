-- Prove2me | solution 1 for JoinMultipartiteSNFCore.multipartite_caseA_even_count
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-09T03:13:20.389245+00:00
-- url     : https://prove2.me/submissions/c89c40b5-fd34-4af4-80cf-92ae545523fa


theorem solution (N k r1 r2 s : Nat)
    (hk : k = r1 + r2 + s) (hr2 : r2 ≥ 1) (hN : N ≥ r1 + 2 * (r2 + s)) :
    (k - 1) + (N - 2 * (r2 + s) - r1 + 2) + s + (r2 - 1) = N := by
  intros
  first | omega | decide | grind
#print axioms solution
