-- Prove2me | solution 1 for FullHolant.Supplement.lemma_F_6_8_rotation_relation
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T09:26:43.888767+00:00
-- url     : https://prove2.me/submissions/88f00ede-9f4b-47ad-90e9-932da04325ad

import Mathlib

set_option autoImplicit false

theorem solution
    (u v w x l : ℂ) (hdet : u * x - v * w ≠ 0)
    (hrel : !![1, 0; 0, -1] * !![u, v; w, x] * !![1, 0; 0, -1] = l • !![x, -v; -w, u]) :
    ((v ≠ 0 ∨ w ≠ 0) → l = 1 ∧ u = x) ∧
    (v = 0 → w = 0 → ∃ c : ℂ, !![u, v; w, x] * !![u, v; w, x] = c • (1 : Matrix (Fin 2) (Fin 2) ℂ)) ∧
    (∀ (D B : Matrix (Fin 2) (Fin 2) ℂ) (q : ℂ), D.transpose * !![0, 1; 1, 0] * D = q • !![0, 1; 1, 0] →
      (D * B * D.transpose) * !![0, 1; 1, 0] * D = q • (D * (B * !![0, 1; 1, 0]))) := by
  have e00 := congrFun (congrFun hrel 0) 0
  have e01 := congrFun (congrFun hrel 0) 1
  have e10 := congrFun (congrFun hrel 1) 0
  have e11 := congrFun (congrFun hrel 1) 1
  simp [Matrix.mul_apply, Fin.sum_univ_two] at e00 e01 e10 e11
  refine ⟨?_, ?_, ?_⟩
  · intro hvw
    have hl : l = 1 := by
      rcases hvw with hv | hw
      · have : (l - 1) * v = 0 := by linear_combination -e01
        exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right hv)
      · have : (l - 1) * w = 0 := by linear_combination -e10
        exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right hw)
    subst hl
    exact ⟨rfl, by linear_combination e00⟩
  · intro hv hw
    subst hv; subst hw
    have hu : u ≠ 0 := by intro h; apply hdet; rw [h]; ring
    have hl2 : l ^ 2 = 1 := by
      have : u * (l ^ 2 - 1) = 0 := by linear_combination -l * e11 - e00
      exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left hu)
    refine ⟨u ^ 2, ?_⟩
    have hux : x ^ 2 = u ^ 2 := by
      have : x = l * u := by linear_combination e11
      rw [this]; linear_combination u ^ 2 * hl2
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
      first | linear_combination (0 : ℂ) | linear_combination hux
  · intro D B q hD
    calc (D * B * D.transpose) * !![0, 1; 1, 0] * D
        = D * B * (D.transpose * !![0, 1; 1, 0] * D) := by simp only [Matrix.mul_assoc]
      _ = q • (D * (B * !![0, 1; 1, 0])) := by
          rw [hD, Matrix.mul_smul, Matrix.mul_assoc]
