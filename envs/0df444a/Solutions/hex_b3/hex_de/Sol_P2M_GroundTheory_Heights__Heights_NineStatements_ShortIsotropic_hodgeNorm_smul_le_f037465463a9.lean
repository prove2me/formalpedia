-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_NineStatements_ShortIsotropic_hodgeNorm_smul_le_f037465463a9
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T11:47:07.224824+00:00
-- url     : https://prove2.me/submissions/edac452c-a162-4aaa-8943-cf350ba5fa7e

import Mathlib
import Definitions.hex_68.hex_d3.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_Objects
import Definitions.hex_3b.hex_6f.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_ShortIsotropic

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NineStatements
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo NumberField GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped Matrix
variable {II : IntersectionSystem} {Ψ : Type} [Fintype Ψ] {K : Type} [Fintype K] {ι : K → Type}
  [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω] [Algebra ℚ Ω] {E : Ψ → Type} [∀ τ, AddCommGroup (E τ)]
  [∀ τ, Module Ω (E τ)] {Em : Type} [Field Em] [NumberField Em] [IsCMField Em]
open GroundTheory.Heights₂.Heights.NineStatements.ShortIsotropic
variable {Em : Type} [Field Em] [NumberField Em] [IsCMField Em] {Ψ : Type} [Fintype Ψ] {N j : ℕ}
namespace GroundTheory.Heights₂.Heights.NineStatements.ShortIsotropic
theorem _root_.solution (A : HermDatum Em Ψ N j) (P : Ψ → Matrix (Fin N) (Fin N) ℂ) {vr : ℝ} (c : Em)
    (hc : ∀ σ : Em →+* ℂ, ‖σ c‖ ≤ vr) (x : Fin N → Em) :
    A.hodgeNorm P (c • x) ≤ vr * A.hodgeNorm P x := by
  have h0 : 0 ≤ vr := (norm_nonneg _).trans (hc (Classical.choice inferInstance))
  have hsq : A.hodgeNormSq P (c • x) ≤ vr ^ 2 * A.hodgeNormSq P x := by
    unfold HermDatum.hodgeNormSq
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun τ _ => ?_
    have hv : ((P τ)⁻¹ *ᵥ fun a => A.emb τ ((c • x) a)) =
        A.emb τ c • ((P τ)⁻¹ *ᵥ fun a => A.emb τ (x a)) := by
      rw [← Matrix.mulVec_smul]
      congr 1
      ext a
      simp [smul_eq_mul]
    have hS : ∑ c', ‖(A.emb τ c • ((P τ)⁻¹ *ᵥ fun a => A.emb τ (x a))) c'‖ ^ 2 =
        ‖A.emb τ c‖ ^ 2 * ∑ c', ‖((P τ)⁻¹ *ᵥ fun a => A.emb τ (x a)) c'‖ ^ 2 := by
      rw [Finset.mul_sum]
      simp [mul_pow]
    rw [hv, hS]
    have ht : ‖A.emb τ c‖ ^ 2 ≤ vr ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hc _) 2
    calc 2 * ‖A.emb τ A.ξ‖ * (‖A.emb τ c‖ ^ 2 * ∑ c', ‖((P τ)⁻¹ *ᵥ fun a => A.emb τ (x a)) c'‖ ^ 2)
        = ‖A.emb τ c‖ ^ 2 * (2 * ‖A.emb τ A.ξ‖ * ∑ c', ‖((P τ)⁻¹ *ᵥ fun a => A.emb τ (x a)) c'‖ ^ 2) := by ring
      _ ≤ vr ^ 2 * (2 * ‖A.emb τ A.ξ‖ * ∑ c', ‖((P τ)⁻¹ *ᵥ fun a => A.emb τ (x a)) c'‖ ^ 2) :=
        mul_le_mul_of_nonneg_right ht (by positivity)
  unfold HermDatum.hodgeNorm
  calc Real.sqrt (A.hodgeNormSq P (c • x)) ≤ Real.sqrt (vr ^ 2 * A.hodgeNormSq P x) := Real.sqrt_le_sqrt hsq
    _ = vr * Real.sqrt (A.hodgeNormSq P x) := by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq h0]
end GroundTheory.Heights₂.Heights.NineStatements.ShortIsotropic
