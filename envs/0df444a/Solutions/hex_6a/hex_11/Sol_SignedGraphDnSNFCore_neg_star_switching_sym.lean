-- Prove2me | solution 1 for SignedGraphDnSNFCore.neg_star_switching_sym
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T21:53:34.550237+00:00
-- url     : https://prove2.me/submissions/f958b581-01bd-4a04-9ad2-933e712b025b

theorem solution (n r : Nat) :
    r * (n - 1 - r) = (n - 1 - r) * r :=
  Nat.mul_comm r (n - 1 - r)
