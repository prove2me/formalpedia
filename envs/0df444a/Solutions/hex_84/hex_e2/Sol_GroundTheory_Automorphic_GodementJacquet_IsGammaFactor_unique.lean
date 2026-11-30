-- Prove2me | solution 1 for GroundTheory.Automorphic.GodementJacquet.IsGammaFactor.unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T15:22:45.214322+00:00
-- url     : https://prove2.me/submissions/28372fb1-37b1-458f-9b68-4469e21a47ef

import Mathlib
import Definitions.hex_4f.hex_68.Def_GroundTheory_AutomorphicForms_GL2_GJLocalFECoeff
import Definitions.hex_1d.hex_13.Def_GroundTheory_AutomorphicForms_WhittakerCriterion
import Definitions.hex_16.hex_a6.Def_GroundTheory_AutomorphicForms_GL2_GJLocalFEGamma
import Theorems.hex_53.hex_48.Thm_GroundTheory_Automorphic_GodementJacquet_RatFE_unique
import Theorems.hex_d7.hex_4b.Thm_GroundTheory_Automorphic_GodementJacquet_eq_of_eval_qs_eq_right
import Theorems.hex_c9.hex_86.Thm_GroundTheory_Automorphic_GodementJacquet_one_mem_zetaIdeal
import Theorems.hex_df.hex_fe.Thm_GroundTheory_Automorphic_exists_ne_zero_of_isIrreducible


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
namespace IsGammaFactor
theorem _root_.solution [π.IsIrreducible] (hπ : IsAdmissible π) {μ : Measure (GL (Fin n) F)}
    [μ.IsHaarMeasure] {ψ : AddChar F Circle} {γ γ' : RatFunc ℂ} (h : IsGammaFactor F π μ ψ γ)
    (h' : IsGammaFactor F π μ ψ γ') : γ = γ' := by
  classical
  obtain ⟨v₀, hv₀⟩ := exists_ne_zero_of_isIrreducible (ρ := π)
  have : Nontrivial V := ⟨⟨v₀, 0, hv₀⟩⟩
  have h1 := one_mem_zetaIdeal μ hπ.1 (π := π)
  obtain ⟨R, hR, hR0⟩ : ∃ R ∈ zetaSet π μ, R ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have hbot : zetaIdeal π μ = ⊥ := Submodule.span_eq_bot.2 hcon
    rw [hbot, Submodule.mem_bot] at h1
    exact one_ne_zero h1
  obtain ⟨Φ, v, ℓ, hΦ, hℓ, s₀, hZ⟩ := hR
  refine RatFE.unique (h Φ hΦ v ℓ hℓ) (h' Φ hΦ v ℓ hℓ) fun t => ?_
  by_contra hcon
  push Not at hcon
  apply hR0
  refine eq_of_eval_qs_eq_right (F := F) (s₁ := max t s₀) fun s hs => ?_
  rw [max_lt_iff] at hs
  rw [← hZ s hs.2, hcon s hs.1, RatFunc.eval_zero]
end IsGammaFactor
end GroundTheory.Automorphic.GodementJacquet
