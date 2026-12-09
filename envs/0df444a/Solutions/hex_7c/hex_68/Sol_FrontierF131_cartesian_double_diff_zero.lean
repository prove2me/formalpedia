-- Prove2me | solution 1 for FrontierF131.cartesian_double_diff_zero
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T22:45:34.731757+00:00
-- url     : https://prove2.me/submissions/0c0cfcc6-b531-4549-b80e-775d5856461b

theorem solution (a0 ai b0 bj : Int) :
    (ai + bj) - (ai + b0) - (a0 + bj) + (a0 + b0) = 0 := by
  omega
