-- Prove2me | solution 1 for HKOT23.FiniteSampler.fixed_column_compression
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-09T10:41:57.70892+00:00
-- url     : https://prove2.me/submissions/fc8c5d8b-6d88-458d-80fe-fd16541c4a3a

import Mathlib

set_option autoImplicit false
set_option linter.all false

open Matrix

theorem solution (n : ℕ) (U : Matrix.specialUnitaryGroup (Fin 1 ⊕ Fin n) ℂ)
    (hcol : ∀ i, U.val i (Sum.inl 0) = if i = Sum.inl 0 then 1 else 0) :
    ∃ V : Matrix.specialUnitaryGroup (Fin n) ℂ, U.val = Matrix.fromBlocks 1 0 0 V.val := by
  let A := U.val
  change ∀ i, A i (Sum.inl 0) = if i = Sum.inl 0 then 1 else 0 at hcol
  obtain ⟨hUnit,hDet⟩ := Matrix.mem_specialUnitaryGroup_iff.mp U.property
  have H : Aᴴ*A = 1 := by
    exact (Unitary.mem_iff.mp hUnit).1
  have hrow (j : Fin n) : A (Sum.inl 0) (Sum.inr j) = 0 := by
    have equality := congrArg (fun M : Matrix (Fin 1 ⊕ Fin n) (Fin 1 ⊕ Fin n) ℂ => M (.inl 0) (.inr j)) H
    simpa [Matrix.mul_apply,Matrix.conjTranspose_apply,hcol,Matrix.one_apply] using equality
  let B := A.submatrix (Sum.inr : Fin n → Fin 1 ⊕ Fin n) Sum.inr
  have hsplit : A = Matrix.fromBlocks 1 0 0 B := by
    ext i j
    rcases i with i|i <;> rcases j with j|j
    · have hᵢ : i = 0 := Subsingleton.elim _ _
      have hⱼ : j = 0 := Subsingleton.elim _ _
      subst i j
      simp [hcol]
    · have hᵢ : i = 0 := Subsingleton.elim _ _
      subst i
      simpa using hrow j
    · have hⱼ : j = 0 := Subsingleton.elim _ _
      subst j
      simp [hcol]
    · rfl
  have hUB : B ∈ Matrix.unitaryGroup (Fin n) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]
    change B*Bᴴ = 1
    have H' : A*Aᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hUnit
    rw [hsplit,Matrix.fromBlocks_conjTranspose,Matrix.fromBlocks_multiply] at H'
    have H22 := congrArg (Matrix.toBlocks₂₂) H'
    have hOne : Matrix.toBlocks₂₂ (1 : Matrix (Fin 1 ⊕ Fin n) (Fin 1 ⊕ Fin n) ℂ) = 1 := by
      ext i j; simp [Matrix.toBlocks₂₂,Matrix.one_apply]
    simpa [hOne] using H22
  have hDetB : B.det = 1 := by
    change A.det = 1 at hDet
    rw [hsplit,Matrix.det_fromBlocks_zero₂₁,Matrix.det_one,one_mul] at hDet
    exact hDet
  exact ⟨⟨B,Matrix.mem_specialUnitaryGroup_iff.mpr ⟨hUB,hDetB⟩⟩,hsplit⟩
