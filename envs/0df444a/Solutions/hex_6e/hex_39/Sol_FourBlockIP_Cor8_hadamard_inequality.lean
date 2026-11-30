-- Prove2me | solution 1 for FourBlockIP.Cor8.hadamard_inequality
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T18:32:34.012776+00:00
-- url     : https://prove2.me/submissions/636681a5-4354-442f-ac2d-11bb1ae89efe

import Mathlib

open Matrix

theorem solution {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    |A.det| ≤ ∏ i, Real.sqrt (∑ j, A i j ^ 2) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n) := ⟨by simp⟩
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  let o : Orientation ℝ (EuclideanSpace ℝ (Fin n)) (Fin n) := b.toBasis.orientation
  let v : Fin n → EuclideanSpace ℝ (Fin n) := fun i => WithLp.toLp 2 (A i)
  have h1 := o.abs_volumeForm_apply_le v
  rw [o.volumeForm_robust' b v] at h1
  have hdet : b.toBasis.det v = A.det := by
    rw [Module.Basis.det_apply]
    have : b.toBasis.toMatrix v = Aᵀ := by
      ext i j
      simp [Module.Basis.toMatrix_apply, b, v]
    rw [this, det_transpose]
  have hn : ∀ i, ‖v i‖ = Real.sqrt (∑ j, A i j ^ 2) := by
    intro i
    rw [EuclideanSpace.norm_eq]
    simp [v, Real.norm_eq_abs, sq_abs]
  rw [hdet] at h1
  simpa [hn] using h1
