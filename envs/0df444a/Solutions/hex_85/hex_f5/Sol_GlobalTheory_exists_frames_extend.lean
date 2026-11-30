-- Prove2me | solution 1 for GlobalTheory.exists_frames_extend
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T02:21:32.684301+00:00
-- url     : https://prove2.me/submissions/442fb36a-830b-431f-8d94-60bc18d1d9de

import Mathlib
import Definitions.hex_9f.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryConjugateMatrixFamily
import Theorems.hex_12.hex_96.Thm_GlobalTheory_rectId_eq_fromCols

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution (K : Type) [Field K] (N n : ℕ) (g : Matrix (Fin N) (Fin n) K)
    (M : Matrix (Fin n) (Fin n) K) (A : (K →+* ℂ) → Matrix (Fin N) (Fin N) ℂ) (hN : N ≤ n)
    (hM : M.det ≠ 0)
    (hg : g * M = (Matrix.of fun (j : Fin N) (k : Fin n) =>
      if (j : ℕ) = (k : ℕ) then (1 : K) else 0))
    (hA : ∀ σ, (A σ).det ≠ 0)
    (hU : ∀ σ, ∃ U ∈ Matrix.unitaryGroup (Fin N) ℂ,
      A ((starRingEnd ℂ).comp σ) = (A σ).map (starRingEnd ℂ) * U) :
    ∃ A' : (K →+* ℂ) → Matrix (Fin n) (Fin n) ℂ, (∀ σ, (A' σ).det ≠ 0) ∧
      (∀ σ, ∃ U ∈ Matrix.unitaryGroup (Fin n) ℂ,
        A' ((starRingEnd ℂ).comp σ) = (A' σ).map (starRingEnd ℂ) * U) ∧
      ∀ σ : K →+* ℂ, g.map σ * A' σ = A σ * (Matrix.of fun (j : Fin N) (k : Fin n) =>
        if (j : ℕ) = (k : ℕ) then (1 : ℂ) else 0) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hN
  let E : Matrix (Fin N) (Fin N) ℂ → Matrix (Fin (N + r)) (Fin (N + r)) ℂ := fun B =>
    (Matrix.fromBlocks B 0 0 (1 : Matrix (Fin r) (Fin r) ℂ)).submatrix
      finSumFinEquiv.symm finSumFinEquiv.symm
  have Edet : ∀ B, (E B).det = B.det := fun B => by
    simp [E, Matrix.det_submatrix_equiv_self]
  have Emul : ∀ B C, E (B * C) = E B * E C := fun B C => by
    simp [E, Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply]
  have Eone : E 1 = 1 := by simp [E]
  have Estar : ∀ B, E (star B) = star (E B) := fun B => by
    simp [E, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_submatrix,
      Matrix.fromBlocks_conjTranspose]
  have Emap : ∀ B, E (B.map (starRingEnd ℂ)) = (E B).map (starRingEnd ℂ) := fun B => by
    simp only [E]
    rw [← Matrix.submatrix_map, Matrix.fromBlocks_map]
    simp
  refine ⟨fun σ => M.map σ * E (A σ), fun σ => ?_, fun σ => ?_, fun σ => ?_⟩
  · rw [Matrix.det_mul, Edet]
    refine mul_ne_zero ?_ (hA σ)
    have h := σ.map_det M
    rw [RingHom.mapMatrix_apply] at h
    rw [← h]
    exact (_root_.map_ne_zero σ).2 hM
  · obtain ⟨U, hUm, hUe⟩ := hU σ
    refine ⟨E U, ?_, ?_⟩
    · rw [Matrix.mem_unitaryGroup_iff] at hUm ⊢
      rw [← Estar, ← Emul, hUm, Eone]
    · simp only
      rw [hUe, Emul, Emap, Matrix.map_mul, Matrix.map_map, Matrix.mul_assoc]
      rfl
  · simp only
    rw [← Matrix.mul_assoc, ← Matrix.map_mul, hg]
    have h1 : (Matrix.of fun (j : Fin N) (k : Fin (N + r)) =>
        if (j : ℕ) = (k : ℕ) then (1 : K) else 0).map σ
        = (Matrix.of fun (j : Fin N) (k : Fin (N + r)) =>
        if (j : ℕ) = (k : ℕ) then (1 : ℂ) else 0) := by
      ext j k
      simp [apply_ite σ]
    rw [h1, rectId_eq_fromCols]
    simp only [E]
    rw [Matrix.submatrix_mul_equiv, Matrix.fromCols_mul_fromBlocks]
    ext j k
    obtain ⟨k, rfl⟩ := finSumFinEquiv.surjective k
    rcases k with k | k
    · simp [Matrix.mul_apply, Matrix.one_apply]
    · simp [Matrix.mul_apply]
end GlobalTheory
