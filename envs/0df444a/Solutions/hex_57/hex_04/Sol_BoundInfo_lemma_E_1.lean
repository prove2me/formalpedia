-- Prove2me | solution 1 for BoundInfo.lemma_E_1
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-09T15:19:24.357828+00:00
-- url     : https://prove2.me/submissions/c9f4c17a-4444-4509-815f-b3bcafec6a5e

import Mathlib
import Definitions.hex_d2.hex_22.Def_BoundInfo_PauwelsTableI

set_option autoImplicit false

open Classical

open BoundInfo in
theorem solution :
    (∀ a b : ℝ, (a • matA + b • matB).det = a * b / 36) ∧
    (∀ a b : ℝ, a • matA + b • matB ≠ 0 → (∀ i j, 0 ≤ (a • matA + b • matB) i j) →
      (a • matA + b • matB).rank = 1 →
      (∃ c : ℝ, 0 < c ∧ a • matA + b • matB = c • matA) ∨
        (∃ c : ℝ, 0 < c ∧ a • matA + b • matB = c • matB)) := by
  have hdet : ∀ a b : ℝ, (a • matA + b • matB).det = a * b / 36 := by
    intro a b
    simp [Matrix.det_fin_two, matA, matB]
    ring
  refine ⟨hdet, ?_⟩
  intro a b hne hnn hrank
  have hab : a * b = 0 := by
    by_contra h
    have hd : (a • matA + b • matB).det ≠ 0 := by
      rw [hdet]; intro h'; apply h; linarith
    have hu : IsUnit (a • matA + b • matB) :=
      (Matrix.isUnit_iff_isUnit_det _).mpr (Ne.isUnit hd)
    have := Matrix.rank_of_isUnit _ hu
    rw [hrank] at this
    simp at this
  rcases mul_eq_zero.mp hab with ha | hb
  · subst ha
    right
    have h00 := hnn 0 0
    simp [matB] at h00
    have hb : b ≠ 0 := by
      rintro rfl; apply hne; simp
    exact ⟨b, lt_of_le_of_ne (by linarith) (Ne.symm hb), by simp⟩
  · subst hb
    left
    have h00 := hnn 0 0
    simp [matA] at h00
    have ha : a ≠ 0 := by
      rintro rfl; apply hne; simp
    exact ⟨a, lt_of_le_of_ne (by linarith) (Ne.symm ha), by simp⟩
