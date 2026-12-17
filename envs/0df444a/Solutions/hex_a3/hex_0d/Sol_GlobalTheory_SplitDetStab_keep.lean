-- Prove2me | solution 1 for GlobalTheory.SplitDetStab.keep
-- status  : ACCEPTED   (prove)
-- author  : @soRaX-dot-curiou5
-- created : 2026-12-09T09:55:02.224987+00:00
-- url     : https://prove2.me/submissions/2d308c24-d453-405c-8815-71bc04eff24d

import Mathlib

open NumberField IsDedekindDomain
open scoped Matrix
noncomputable section

theorem solution {K : Type} [Field K] (O : ValuationSubring K) {n : ℕ} (b : GL (Fin n) K) (Q : Matrix (Fin n) (Fin n) K)
    (hQ : ∀ i j, ((b⁻¹ : GL (Fin n) K).val * Q * b.val) i j ∈ O) {c : K} (hc : c ∈ O) (y : Fin n → K)
    (hy : ∀ i, ((b⁻¹ : GL (Fin n) K).val *ᵥ y) i ∈ O) (i : Fin n) :
    ((b⁻¹ : GL (Fin n) K).val *ᵥ ((1 + c • Q) *ᵥ y)) i ∈ O := by
  set B := (b⁻¹ : GL (Fin n) K).val
  have hb : b.val * B = 1 := b.mul_inv
  have key : B *ᵥ ((1 + c • Q) *ᵥ y) = B *ᵥ y + c • ((B * Q * b.val) *ᵥ (B *ᵥ y)) := by
    have e1 : (B * Q * b.val) *ᵥ (B *ᵥ y) = (B * Q) *ᵥ y := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_assoc (B * Q), hb, Matrix.mul_one]
    rw [e1, Matrix.add_mulVec,
      Matrix.one_mulVec, Matrix.mulVec_add, Matrix.smul_mulVec, Matrix.mulVec_smul,
      Matrix.mulVec_mulVec]
  rw [key]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  refine add_mem (hy i) (mul_mem hc ?_)
  simp only [Matrix.mulVec, dotProduct]
  exact sum_mem fun j _ => mul_mem (hQ i j) (hy j)
