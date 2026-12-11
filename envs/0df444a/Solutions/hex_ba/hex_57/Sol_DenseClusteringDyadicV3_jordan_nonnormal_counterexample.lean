-- Prove2me | solution 1 for DenseClusteringDyadicV3.jordan_nonnormal_counterexample
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T04:50:55.324269+00:00
-- url     : https://prove2.me/submissions/5fd61764-d2f3-4b80-9457-1eabe9ad382f

import Definitions.hex_b2.hex_f4.Def_DenseClusteringDyadicV3_8JPSDE

open DenseClusteringDyadicV3 DenseClusteringDyadicV3.Mat2

theorem solution (M : Int) (hM : 0 < M) :
    let J : Mat2 := ⟨0, M, 0, 0⟩
    (Mat2.mul J J = ⟨0, 0, 0, 0⟩) ∧
    (normSq2 (Mat2.apply J 0 1) = M * M) ∧
    (0 < M * M) := by
  refine ⟨?_, ?_, Int.mul_pos hM hM⟩
  · unfold Mat2.mul; simp
  · unfold normSq2 dot2 Mat2.apply; grind
