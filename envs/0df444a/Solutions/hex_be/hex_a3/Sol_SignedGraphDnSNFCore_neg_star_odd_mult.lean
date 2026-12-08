-- Prove2me | solution 1 for SignedGraphDnSNFCore.neg_star_odd_mult
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T21:53:51.355224+00:00
-- url     : https://prove2.me/submissions/320bfd58-003c-4c65-b99e-167a41df1633

theorem solution (n : Nat) (hn : 4 <= n) :
    3 + (n - 4) + 1 = n := by
  omega
