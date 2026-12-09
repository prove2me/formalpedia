-- Prove2me | solution 1 for JoinMultipartiteSNFCore.multipartite_caseB_even_s1_count
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-09T03:13:43.264024+00:00
-- url     : https://prove2.me/submissions/233e26b1-6e57-44ee-a147-912d58f0e4af


theorem solution (N k r1 : Nat)
    (hk : k = r1 + 1) (hN : N ≥ r1 + 2) :
    (k - 1) + (N - 2 - r1 + 1) + 1 = N := by
  intros
  first | omega | decide | grind
#print axioms solution
