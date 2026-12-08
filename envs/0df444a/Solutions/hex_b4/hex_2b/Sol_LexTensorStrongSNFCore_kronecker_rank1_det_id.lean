-- Prove2me | solution 1 for LexTensorStrongSNFCore.kronecker_rank1_det_id
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T21:59:27.497474+00:00
-- url     : https://prove2.me/submissions/62006d8f-4a05-425e-99e3-43f19a432b6c

theorem solution (x y m : Int) :
    (x + y) * (m * x) - (-(m - 1) * x) * (-x) = (x + m * y) * x := by
  have h1 : (x + y) * (m * x) = m * (x * x) + m * (y * x) := by
    rw [Int.add_mul]
    have ha : x * (m * x) = m * (x * x) := by
      rw [← Int.mul_assoc, Int.mul_comm x m, Int.mul_assoc]
    have hb : y * (m * x) = m * (y * x) := by
      rw [← Int.mul_assoc, Int.mul_comm y m, Int.mul_assoc]
    rw [ha, hb]
  have h2 : (-(m - 1) * x) * (-x) = m * (x * x) - x * x := by
    have hneg : (-(m - 1) * x) * (-x) = ((m - 1) * x) * x := by
      rw [Int.neg_mul, Int.neg_mul_neg]
    rw [hneg, Int.sub_mul, Int.one_mul, Int.sub_mul, Int.mul_assoc]
  have hR : (x + m * y) * x = x * x + m * (y * x) := by
    rw [Int.add_mul, Int.mul_assoc]
  rw [h1, h2, hR]
  omega
