-- Prove2me | solution 1 for FullHolant.Supplement.lemma_F_6_20_segre_ruling
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T12:15:31.539345+00:00
-- url     : https://prove2.me/submissions/3f3944c1-3507-4cb3-9c2b-a7e7464a5d30

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Complex.Basic

theorem solution (u u' v v' : Fin 2 → ℂ) :
    (∀ c : ℂ, (Matrix.of fun i j => u i * v j + c * (u' i * v' j)).det
        = c * (u 0 * u' 1 - u 1 * u' 0) * (v 0 * v' 1 - v 1 * v' 0)) ∧
    ((u 0 * u' 1 - u 1 * u' 0) ≠ 0 → (v 0 * v' 1 - v 1 * v' 0) ≠ 0 →
      ∀ c : ℂ, c ≠ 0 → (Matrix.of fun i j => u i * v j + c * (u' i * v' j)).det ≠ 0) ∧
    (∀ w x : Fin 2 → ℂ, (Matrix.of fun i j => w i * x j).det = 0) := by
  have key : ∀ c : ℂ, (Matrix.of fun i j => u i * v j + c * (u' i * v' j)).det
      = c * (u 0 * u' 1 - u 1 * u' 0) * (v 0 * v' 1 - v 1 * v' 0) := by
    intro c
    rw [Matrix.det_fin_two]
    simp only [Matrix.of_apply]
    ring
  refine ⟨key, ?_, ?_⟩
  · intro hu hv c hc
    rw [key]
    exact mul_ne_zero (mul_ne_zero hc hu) hv
  · intro w x
    rw [Matrix.det_fin_two]
    simp only [Matrix.of_apply]
    ring
