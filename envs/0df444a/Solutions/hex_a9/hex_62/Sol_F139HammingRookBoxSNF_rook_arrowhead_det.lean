-- Prove2me | solution 1 for F139HammingRookBoxSNF.rook_arrowhead_det
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T22:35:22.85312+00:00
-- url     : https://prove2.me/submissions/097bc6c0-c8a1-4e2f-9ee5-a27d4e231d37

theorem solution (m n : Int) :
    -(m - 1) * (-n) - (n - 1) * (-m) = 2 * (m * n) - m - n := by
  have h1 : (m - 1) * (-n) = -(m * n) + n := by
    rw [Int.sub_mul, Int.mul_neg, Int.one_mul]
    omega
  have h2 : (n - 1) * (-m) = -(m * n) + m := by
    rw [Int.sub_mul, Int.mul_neg, Int.one_mul, Int.mul_comm n m]
    omega
  have h3 : -(m - 1) * (-n) = m * n - n := by
    rw [Int.neg_mul, h1]
    omega
  omega
