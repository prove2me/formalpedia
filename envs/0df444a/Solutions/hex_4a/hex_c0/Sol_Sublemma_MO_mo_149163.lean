-- Prove2me | solution 1 for Sublemma.MO.mo_149163
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-17T01:39:52.259262+00:00
-- url     : https://prove2.me/submissions/7dc59425-df88-4e40-afb9-9110840f0a94

import Mathlib
import Definitions.hex_98.hex_bf.Def_Sublemma_Rem_mo_149163

set_option autoImplicit false

open Problem
open scoped Matrix

/-!
MathOverflow 149163 (argument of the merged proof). The characteristic polynomial identity is
Mathlib's `Matrix.charpoly_mul_comm_of_le` for `(Xᵀ, X)`. For `μ > 0` and any pair `A`, `B`, if
`A B v = μ v` then `B A (B v) = B (A B v) = μ B v` and `μ^(-1/2) A (μ^(-1/2) B v) = v`; applying this to
`(X, Xᵀ)` and `(Xᵀ, X)` makes `v ↦ μ^(-1/2) Xᵀ v` and `w ↦ μ^(-1/2) X w` inverse maps between the
eigenspaces, and `(Xᵀ v) ⬝ (Xᵀ w) = v ⬝ (X Xᵀ w) = μ (v ⬝ w)` gives the isometry.
-/

open Problem Matrix in
theorem solution : ∀ (n T : ℕ) (X : Matrix (Fin n) (Fin T) ℝ), n ≤ T →
    (Xᵀ * X).charpoly = Polynomial.X ^ (T - n) * (X * Xᵀ).charpoly ∧
    ∀ μ : ℝ, 0 < μ →
      ∃ e : spatialModes X μ ≃ₗ[ℝ] temporalModes X μ,
        (∀ v, (e v).val = (Real.sqrt μ)⁻¹ • (Xᵀ *ᵥ v.val)) ∧
        (∀ w, (e.symm w).val = (Real.sqrt μ)⁻¹ • (X *ᵥ w.val)) ∧
        ∀ v w, dotProduct (e v).val (e w).val = dotProduct v.val w.val := by
  intro n T X hnT
  refine ⟨by simpa using charpoly_mul_comm_of_le Xᵀ X (by simpa using hnT), fun μ hμ => ?_⟩
  have hinv : (√μ)⁻¹ * (√μ)⁻¹ * μ = 1 := by
    rw [← mul_inv, Real.mul_self_sqrt hμ.le, inv_mul_cancel₀ hμ.ne']
  have h {m k : ℕ} (A : Matrix (Fin m) (Fin k) ℝ) (B : Matrix (Fin k) (Fin m) ℝ) (v : Fin m → ℝ)
      (hv : v ∈ Module.End.eigenspace (A * B).mulVecLin μ) :
      (√μ)⁻¹ • (B *ᵥ v) ∈ Module.End.eigenspace (B * A).mulVecLin μ ∧
        (√μ)⁻¹ • (A *ᵥ ((√μ)⁻¹ • (B *ᵥ v))) = v := by
    rw [Module.End.mem_eigenspace_iff, mulVecLin_apply] at *
    constructor
    · rw [mulVec_smul, mulVec_mulVec, Matrix.mul_assoc, ← mulVec_mulVec, hv, mulVec_smul, smul_comm]
    · rw [mulVec_smul, mulVec_mulVec, hv, smul_smul, smul_smul, hinv, one_smul]
  refine ⟨.ofLinear (((√μ)⁻¹ • Xᵀ.mulVecLin).restrict fun v hv => (h X Xᵀ v hv).1)
    (((√μ)⁻¹ • X.mulVecLin).restrict fun w hw => (h Xᵀ X w hw).1)
    (LinearMap.ext fun w => Subtype.ext (h Xᵀ X w.1 w.2).2)
    (LinearMap.ext fun v => Subtype.ext (h X Xᵀ v.1 v.2).2), fun _ => rfl, fun _ => rfl, fun v w => ?_⟩
  show ((√μ)⁻¹ • (Xᵀ *ᵥ v.1)) ⬝ᵥ ((√μ)⁻¹ • (Xᵀ *ᵥ w.1)) = v.1 ⬝ᵥ w.1
  have hw : (X * Xᵀ) *ᵥ w.1 = μ • w.1 := Module.End.mem_eigenspace_iff.mp w.2
  rw [smul_dotProduct, dotProduct_smul, mulVec_transpose, ← dotProduct_mulVec, mulVec_mulVec, hw,
    dotProduct_smul, smul_smul, smul_smul, hinv, one_smul]
