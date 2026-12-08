-- Prove2me | solution 1 for TaylorTwoGraphSNFCore.t15_halving_double_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T10:23:25.568626+00:00
-- url     : https://prove2.me/submissions/568cb61d-bd27-401d-911e-333920263bb6

theorem solution (s d : Int) (hpar : (3 + 3 * d - s) % 2 = 0) :
    (3 : Int) - 2 * ((3 + 3 * d - s) / 2) = s - 3 * d := by omega
