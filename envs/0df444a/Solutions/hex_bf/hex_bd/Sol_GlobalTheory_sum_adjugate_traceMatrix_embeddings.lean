-- Prove2me | solution 1 for GlobalTheory.sum_adjugate_traceMatrix_embeddings
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T13:33:32.90636+00:00
-- url     : https://prove2.me/submissions/a007e6d0-3d5b-480d-9515-d0c4509c18aa

import Mathlib
import Definitions.hex_cd.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnramifiedEmbeddingsSeparatingCombination

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open GlobalTheory
open Classical
namespace GlobalTheory
theorem _root_.solution (E : Type) [Field E] [NumberField E]
    (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosed Ω] (σ φ : E →ₐ[ℚ] Ω) :
    ∑ j, (∑ k, ((Algebra.traceMatrix ℤ (RingOfIntegers.basis E)).adjugate j k : Ω)
        * σ (RingOfIntegers.basis E k : E)) * φ (RingOfIntegers.basis E j : E)
      = if φ = σ then (discr E : Ω) else 0 := by
  set G := Algebra.traceMatrix ℤ (RingOfIntegers.basis E) with hG
  set M := Algebra.embeddingsMatrix ℚ Ω (integralBasis E) with hM
  have hD : (discr E : Ω) ≠ 0 := by exact_mod_cast discr_ne_zero E
  have h1 : G.map (Int.castRingHom Ω) = M * M.transpose := by
    rw [hM, ← Algebra.traceMatrix_eq_embeddingsMatrix_mul_trans]
    ext i j
    simp only [hG, Matrix.map_apply, Algebra.traceMatrix_apply, Algebra.traceForm_apply,
      integralBasis_apply, ← map_mul, eq_intCast]
    have := Algebra.coe_trace_int (RingOfIntegers.basis E i * RingOfIntegers.basis E j)
    rw [RingOfIntegers.coe_eq_algebraMap] at this
    rw [← this, map_intCast]
  have hdet : G.det = discr E := by
    rw [hG, ← Algebra.discr_def]
  have h2 : G.adjugate.map (Int.castRingHom Ω) * G.map (Int.castRingHom Ω)
      = (discr E : Ω) • (1 : Matrix _ _ Ω) := by
    rw [← Matrix.map_mul, Matrix.adjugate_mul, hdet]
    ext i j
    simp only [Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite,
      mul_one, mul_zero, apply_ite (Int.castRingHom Ω), map_zero, eq_intCast]
  have h3 : ((discr E : Ω)⁻¹ • (G.adjugate.map (Int.castRingHom Ω) * M)) * M.transpose = 1 := by
    rw [Matrix.smul_mul, Matrix.mul_assoc, ← h1, h2, smul_smul, inv_mul_cancel₀ hD, one_smul]
  have e : Module.Free.ChooseBasisIndex ℤ (𝓞 E) ≃ (E →ₐ[ℚ] Ω) :=
    Fintype.equivOfCardEq (by
      rw [AlgHom.card, Module.finrank_eq_card_basis (integralBasis E)])
  have h4 := (Matrix.mul_eq_one_comm_of_equiv e).1 h3
  have h5 : M.transpose * (G.adjugate.map (Int.castRingHom Ω) * M) = (discr E : Ω) • 1 := by
    rw [← h4, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hD, one_smul]
  have h6 := congrFun (congrFun h5 φ) σ
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply, hM,
    Algebra.embeddingsMatrix_apply, integralBasis_apply, eq_intCast, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero] at h6
  rw [← h6]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _
end GlobalTheory
