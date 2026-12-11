-- Prove2me | solution 1 for DenseClusteringDyadicV3.symmetric_even_time_norm_sq
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T04:47:52.982919+00:00
-- url     : https://prove2.me/submissions/1427e0a1-0a59-4558-9290-75b6e45e0fab

import Definitions.hex_b2.hex_f4.Def_DenseClusteringDyadicV3_8JPSDE

open DenseClusteringDyadicV3 DenseClusteringDyadicV3.Mat2

theorem solution (A : Mat2) (hsym : A.a12 = A.a21) (v1 v2 : Int) :
    dot2 (v1, v2) (Mat2.apply (Mat2.mul A A) v1 v2) = normSq2 (Mat2.apply A v1 v2) := by
  simp only [dot2, normSq2, Mat2.apply, Mat2.mul, hsym]
  grind
