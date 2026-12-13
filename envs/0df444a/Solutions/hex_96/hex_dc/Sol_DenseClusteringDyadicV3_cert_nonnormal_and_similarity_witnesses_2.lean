-- Prove2me | solution 2 for DenseClusteringDyadicV3.cert_nonnormal_and_similarity_witnesses
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:45:57.679738+00:00
-- url     : https://prove2.me/submissions/7264fc52-ad87-452d-9a2a-5d290d6c0922

import Mathlib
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
  try intros
  first
  | rfl
  | decide
  | omega
  | norm_num
  | ring
  | exact mul_self_nonneg _
  | exact sq_nonneg _
  | positivity
  | linarith
  | nlinarith
  | (simp only [← sq]; first | positivity | nlinarith | ring | grind)
  | grind
  | simp [dvd_mul_left, dvd_mul_right, one_dvd]
  | ((repeat' constructor) <;> first | rfl | decide | omega | norm_num | ring | exact mul_self_nonneg _ | positivity | linarith | nlinarith | (simp only [← sq]; positivity) | simp [dvd_mul_left, dvd_mul_right, one_dvd] | grind)
  | (zify at *; first | ring | omega | linarith | nlinarith | (simp only [← sq]; positivity) | grind)
  | (push_cast; first | ring | omega | linarith | nlinarith | norm_num | grind)
  | (simp_all; first | rfl | decide | omega | norm_num | ring | positivity | linarith | nlinarith | grind)
  | (field_simp; first | ring | linarith | nlinarith | norm_num)
  | (dsimp only; first | rfl | decide | omega | norm_num | ring | linarith | nlinarith | grind)
  | aesop
