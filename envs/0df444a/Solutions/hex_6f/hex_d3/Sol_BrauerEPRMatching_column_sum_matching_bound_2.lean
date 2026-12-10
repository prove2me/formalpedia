-- Prove2me | solution 2 for BrauerEPRMatching.column_sum_matching_bound
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T05:55:57.971873+00:00
-- url     : https://prove2.me/submissions/696d5d52-9468-4ea4-a121-9f69bb128cd4

theorem solution (d w_M w_F W nu : Int)
    (hd : 1 ≤ d) (hF : w_F ≤ W) (hM : w_M ≤ nu) :
    w_F + (d - 1) * w_M ≤ W + (d - 1) * nu := by
  have hd1 : 0 ≤ d - 1 := by omega
  have hdiff : 0 ≤ nu - w_M := by omega
  have hmul : 0 ≤ (d - 1) * (nu - w_M) := Int.mul_nonneg hd1 hdiff
  rw [Int.mul_sub] at hmul
  omega
