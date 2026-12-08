-- Prove2me | solution 1 for SignedGraphDnSNFCore.dn_edge_down_odd_mult
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T21:52:09.766369+00:00
-- url     : https://prove2.me/submissions/37ea7c05-1b97-4b5a-a37a-32d8877547cc

theorem solution (n m : Nat) (hn : 3 <= n) (hm : n <= m) :
    (n - 1) + 1 + (m - n) = m := by
  omega
