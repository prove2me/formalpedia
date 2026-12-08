-- Prove2me | solution 1 for F129LineJoinMultipartiteCore.multipartite_aux_pivot_det
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T20:28:14.681398+00:00
-- url     : https://prove2.me/submissions/d5f3733b-e124-43bf-97b8-1e9c94892b48

theorem solution (d m : Int) :
    d * (m * d) - (-(m - 1) * d) * (-d) = d * d := by
  have h1 : d * (m * d) = m * (d * d) := by
    rw [← Int.mul_assoc, Int.mul_comm d m, Int.mul_assoc]
  have h2 : (-(m - 1) * d) * (-d) = (m - 1) * (d * d) := by
    have ha : -(m - 1) * d = -((m - 1) * d) := Int.neg_mul (m - 1) d
    rw [ha, Int.neg_mul_neg, Int.mul_assoc]
  have h3 : (m - 1) * (d * d) = m * (d * d) - d * d := by
    rw [Int.sub_mul, Int.one_mul]
  rw [h1, h2, h3]
  omega
