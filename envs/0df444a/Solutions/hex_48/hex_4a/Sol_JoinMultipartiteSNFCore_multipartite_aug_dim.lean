-- Prove2me | solution 1 for JoinMultipartiteSNFCore.multipartite_aug_dim
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-09T03:12:47.076354+00:00
-- url     : https://prove2.me/submissions/46297fb3-750c-4a65-a788-74b0954e72f9


theorem solution (N k r1 t : Nat) (hk : k = r1 + t) (hN : N ≥ r1 + 2 * t) :
    k + (N - 2 * t - r1) + (t + 1) = N + 1 := by
  intros
  first | omega | decide | grind
#print axioms solution
