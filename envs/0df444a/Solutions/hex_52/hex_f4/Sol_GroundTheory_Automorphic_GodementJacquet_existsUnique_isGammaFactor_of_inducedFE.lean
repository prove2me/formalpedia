-- Prove2me | solution 1 for GroundTheory.Automorphic.GodementJacquet.existsUnique_isGammaFactor_of_inducedFE
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T17:38:40.111138+00:00
-- url     : https://prove2.me/submissions/1e96d7b2-b5c8-4ef4-8901-6b38d89b734f

import Mathlib
import Definitions.hex_4f.hex_68.Def_GroundTheory_AutomorphicForms_GL2_GJLocalFECoeff
import Definitions.hex_1d.hex_13.Def_GroundTheory_AutomorphicForms_WhittakerCriterion
import Definitions.hex_16.hex_a6.Def_GroundTheory_AutomorphicForms_GL2_GJLocalFEGamma
import Theorems.hex_84.hex_e2.Thm_GroundTheory_Automorphic_GodementJacquet_IsGammaFactor_unique
import Theorems.hex_ac.hex_89.Thm_GroundTheory_Automorphic_GodementJacquet_isGammaFactor_gammaFactor_of_inducedFE
import Theorems.hex_53.hex_48.Thm_GroundTheory_Automorphic_GodementJacquet_RatFE_unique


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
    ∃! γ : RatFunc ℂ, IsGammaFactor F π μ ψ γ :=
  ⟨gammaFactor F π ψ, isGammaFactor_gammaFactor_of_inducedFE hπ μ hψ hψ1 hI, fun _ h =>
    IsGammaFactor.unique hπ h (isGammaFactor_gammaFactor_of_inducedFE hπ μ hψ hψ1 hI)⟩
end GroundTheory.Automorphic.GodementJacquet
