-- Prove2me | solution 1 for MindUploadLiterature.Constraints.homogeneous_kernel
-- status  : ACCEPTED   (prove)
-- author  : @21604
-- created : 2026-12-12T19:30:43.345469+00:00
-- url     : https://prove2.me/submissions/b4a1b3e4-e5af-4f9c-bc7b-e29202c7c059

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Definitions.hex_d8.hex_8d.Def_MLF_Constraints
open scoped BigOperators

open MindUploadLiterature.Constraints
theorem solution (e n m : ℕ) (B : Matrix (Fin e) (Fin n) ℝ)
    (w : Fin e → ℝ) (hw : ∀ k, 0 < w k) (C : Matrix (Fin m) (Fin n) ℝ)
    (z : (Fin n → ℝ) × (Fin m → ℝ)) :
    System B w C z = 0 ↔
    B.mulVec z.1 = 0 ∧ C.mulVec z.1 = 0 ∧ C.transpose.mulVec z.2 = 0 := by
  have energy (x : Fin n → ℝ) : dotProduct x ((Lap B w).mulVec x) =
      ∑ k, w k * ((B.mulVec x) k) ^ 2 := by
    rw [Lap, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    unfold dotProduct
    apply Finset.sum_congr rfl
    intro k _
    rw [Matrix.mulVec_diagonal, pow_two, mul_left_comm]
  have vanish (x : Fin n → ℝ) (h : B.mulVec x = 0) : (Lap B w).mulVec x = 0 := by
    rw [Lap, ← Matrix.mulVec_mulVec, h, Matrix.mulVec_zero]
  constructor
  · intro hz
    have h₁ : (Lap B w).mulVec z.1 + C.transpose.mulVec z.2 = 0 := congrArg Prod.fst hz
    have h₂ : C.mulVec z.1 = 0 := congrArg Prod.snd hz
    have hs := congrArg (dotProduct z.1) h₁
    rw [dotProduct_add, Matrix.dotProduct_mulVec z.1 C.transpose,
      Matrix.vecMul_transpose, h₂, zero_dotProduct, add_zero, dotProduct_zero, energy] at hs
    have hB : B.mulVec z.1 = 0 := by
      funext k
      have h := (Finset.sum_eq_zero_iff_of_nonneg
        (fun i _ => mul_nonneg (hw i).le (sq_nonneg _))).mp hs k (Finset.mem_univ k)
      simpa only [mul_eq_zero, (hw k).ne', false_or, sq_eq_zero_iff, Pi.zero_apply] using h
    rw [vanish _ hB, zero_add] at h₁
    exact ⟨hB, h₂, h₁⟩
  · rintro ⟨hB, hC, hT⟩
    rw [System, vanish _ hB, hC, hT, zero_add]
    rfl
