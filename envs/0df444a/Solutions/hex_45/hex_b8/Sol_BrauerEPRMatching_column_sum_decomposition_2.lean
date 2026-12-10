-- Prove2me | solution 2 for BrauerEPRMatching.column_sum_decomposition
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T05:55:41.388976+00:00
-- url     : https://prove2.me/submissions/d34bd9ad-78fd-4e81-b72e-a8579b5ffc0d

theorem solution (d w_M w_F : Int) :
    d * w_M + (w_F - w_M) = w_F + (d - 1) * w_M := by
  rw [Int.sub_mul, Int.one_mul]
  omega
