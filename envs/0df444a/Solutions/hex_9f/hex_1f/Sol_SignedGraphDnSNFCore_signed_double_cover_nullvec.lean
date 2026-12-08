-- Prove2me | solution 1 for SignedGraphDnSNFCore.signed_double_cover_nullvec
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T21:53:22.962952+00:00
-- url     : https://prove2.me/submissions/28a9cc70-111f-43a6-8190-b930e7df334c

theorem solution (d_neg : Int) :
    (-d_neg) * 2 + (2 * d_neg) * 1 = 0 := by
  rw [Int.neg_mul, Int.mul_one, Int.mul_comm d_neg 2]
  omega
