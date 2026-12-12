-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.Ar.Fan.DomZ.sum_mul_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T11:29:16.428646+00:00
-- url     : https://prove2.me/submissions/e791ffa1-ded4-4917-95fc-f5c7e70522a9

import Mathlib
open scoped MatrixOrder Matrix
theorem solution {n : ℕ} {A G : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosSemidef) (hG : G.PosSemidef) :
    0 ≤ ∑ i, ∑ j, A i j * G i j := by
  have h : ∑ i, ∑ j, A i j * G i j = (A * Gᵀ).trace := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
  rw [h]
  have hGt : Gᵀ.PosSemidef := hG.transpose
  have h0 : (0 : Matrix (Fin n) (Fin n) ℝ) ≤ Gᵀ := hGt.nonneg
  set S := CFC.sqrt Gᵀ with hSdef
  have hSn : 0 ≤ S := CFC.sqrt_nonneg _
  have hS' : Gᵀ = Sᴴ * S := by
    have h1 : S * S = Gᵀ := CFC.sqrt_mul_sqrt_self _ h0
    have h2 : Sᴴ = S := hSn.star_eq
    rw [h2, h1]
  rw [hS', ← Matrix.trace_mul_comm, Matrix.mul_assoc, Matrix.trace_mul_comm]
  have := (hA.mul_mul_conjTranspose_same S).trace_nonneg
  simpa [Matrix.mul_assoc, hSn.star_eq] using this
