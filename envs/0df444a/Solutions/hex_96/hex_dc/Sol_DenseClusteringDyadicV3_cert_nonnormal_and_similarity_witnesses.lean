-- Prove2me | solution 1 for DenseClusteringDyadicV3.cert_nonnormal_and_similarity_witnesses
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T04:52:19.642392+00:00
-- url     : https://prove2.me/submissions/a43e3cdd-a02a-475c-bd33-e256e453fbf4

import Definitions.hex_b2.hex_f4.Def_DenseClusteringDyadicV3_8JPSDE

open DenseClusteringDyadicV3 DenseClusteringDyadicV3.Mat2

theorem solution :
    let J : Mat2 := ⟨0, 1000, 0, 0⟩
    let A : Mat2 := ⟨1, 10, 0, 1⟩
    let Ainv : Mat2 := ⟨1, -10, 0, 1⟩
    let D : Mat2 := ⟨1, 0, 0, -1⟩
    let S_shear := Mat2.mul (Mat2.mul A D) Ainv
    let S_eq : Mat2 := ⟨0, 25, 1, 0⟩
    (Mat2.mul J J = ⟨0, 0, 0, 0⟩) ∧
    (normSq2 (Mat2.apply J 0 1) = 1000000) ∧
    (normSq2 (Mat2.apply S_shear 0 1) = 401) ∧
    (normSq2 (Mat2.apply S_eq 0 1) = 625) := by
  decide
