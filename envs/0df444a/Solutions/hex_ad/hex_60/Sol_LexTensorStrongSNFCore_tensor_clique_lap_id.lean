-- Prove2me | solution 1 for LexTensorStrongSNFCore.tensor_clique_lap_id
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T22:01:04.062629+00:00
-- url     : https://prove2.me/submissions/c92b80d0-4e8f-4cd2-a62e-bf6bec4cabe4

theorem solution (d a m : Int) :
    ((m - 1) * d + a) + m * (-a) = (m - 1) * (d - a) := by
  rw [Int.mul_neg, Int.mul_sub, Int.sub_mul m 1 a, Int.one_mul]
  omega
