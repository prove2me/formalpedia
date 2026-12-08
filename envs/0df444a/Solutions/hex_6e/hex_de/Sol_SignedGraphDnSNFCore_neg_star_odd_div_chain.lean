-- Prove2me | solution 1 for SignedGraphDnSNFCore.neg_star_odd_div_chain
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T21:54:36.446714+00:00
-- url     : https://prove2.me/submissions/b07910c7-8c8c-4cd3-af43-e9cfe01facc3

theorem solution (n r : Nat) :
    n ∣ 4 * r * (n - 1 - r) * n :=
  ⟨4 * r * (n - 1 - r), Nat.mul_comm (4 * r * (n - 1 - r)) n⟩
