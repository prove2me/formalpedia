-- Prove2me | solution 1 for GroundTheory.Automorphic.GodementJacquet.functionalEquation_of_inducedFE
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T16:57:34.706864+00:00
-- url     : https://prove2.me/submissions/d4b5b649-3250-4a3f-a45e-1d909d2bd097

import Mathlib
import Definitions.hex_4f.hex_68.Def_GroundTheory_AutomorphicForms_GL2_GJLocalFECoeff
import Definitions.hex_1d.hex_13.Def_GroundTheory_AutomorphicForms_WhittakerCriterion
import Definitions.hex_16.hex_a6.Def_GroundTheory_AutomorphicForms_GL2_GJLocalFEGamma
import Theorems.hex_84.hex_e2.Thm_GroundTheory_Automorphic_GodementJacquet_IsGammaFactor_unique
import Theorems.hex_1a.hex_a0.Thm_GroundTheory_Automorphic_GodementJacquet_isGammaFactor_gammaFactor
import Theorems.hex_53.hex_48.Thm_GroundTheory_Automorphic_GodementJacquet_RatFE_unique
import Theorems.hex_a6.hex_68.Thm_GroundTheory_Automorphic_GodementJacquet_exists_coeffFE_of_inducedFE


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.GodementJacquet
open Matrix GLnLocal Parabolic MeasureTheory Measures GJMatrix Polynomial
open scoped NNReal
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F] {n : ℕ} [MeasurableSpace (GL (Fin n) F)]
  [BorelSpace (GL (Fin n) F)]
universe u
variable {V : Type u} [AddCommGroup V] [Module ℂ V] {π : Representation ℂ (GL (Fin n) F) V}
namespace GroundTheory.Automorphic.GodementJacquet
theorem _root_.solution [π.IsIrreducible] (hπ : IsAdmissible π)
    (μ : Measure (GL (Fin n) F)) [μ.IsHaarMeasure] {ψ : AddChar F Circle} (hψ : Continuous ψ)
    (hψ1 : ψ ≠ 1)
    (hI : ∀ (β : Fin n → ℕ) (W : Type u) [AddCommGroup W] [Module ℂ W]
      (σ : Representation ℂ (levi F n β) W), IsAdmissible σ → σ.IsIrreducible → IsCuspidal σ →
        ∃ γ, InducedFE F σ μ ψ γ) :
    ∀ Φ : Matrix (Fin n) (Fin n) F → ℂ, IsSchwartzBruhat Φ → ∀ v : V,
      ∀ ℓ ∈ smoothVectors (Representation.dual π),
        (∃ s₁ : ℝ, ∀ s : ℂ, s₁ < s.re → Integrable (fun g : GL (Fin n) F =>
          Φ (g : Matrix (Fin n) (Fin n) F) * matrixCoeff π v ℓ g *
            detPow g (s + ((n : ℂ) - 1) / 2)) μ) ∧
        (∃ s₁ : ℝ, ∀ s : ℂ, s.re < s₁ → Integrable (fun g : GL (Fin n) F =>
          localMatrixFourier ψ Φ (g : Matrix (Fin n) (Fin n) F) * matrixCoeff π v ℓ g⁻¹ *
            detPow g ((1 - s) + ((n : ℂ) - 1) / 2)) μ) ∧
        RatFE F (gammaFactor F π ψ) (zetaIntegral μ Φ (matrixCoeff π v ℓ))
          (fun s => zetaIntegral μ (localMatrixFourier ψ Φ) (fun g => matrixCoeff π v ℓ g⁻¹)
            (1 - s)) := by
  obtain ⟨γ, hγ⟩ := exists_coeffFE_of_inducedFE hπ μ hψ hψ1 hI
  have hG : IsGammaFactor F π μ ψ γ := fun Φ hΦ v ℓ hℓ => (hγ Φ hΦ v ℓ hℓ).2.2
  have heq : gammaFactor F π ψ = γ := IsGammaFactor.unique hπ (isGammaFactor_gammaFactor hπ hG) hG
  intro Φ hΦ v ℓ hℓ
  rw [heq]
  exact hγ Φ hΦ v ℓ hℓ
end GroundTheory.Automorphic.GodementJacquet
