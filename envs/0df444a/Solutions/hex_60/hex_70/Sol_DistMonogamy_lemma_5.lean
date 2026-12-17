-- Prove2me | solution 1 for DistMonogamy.lemma_5
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T18:22:28.389648+00:00
-- url     : https://prove2.me/submissions/9196ab61-786b-431d-94b6-ff792ee62036

import Mathlib
import Definitions.hex_5d.hex_a2.Def_DistMonogamy_Extendible

set_option autoImplicit false

open MatrixMap

open DistMonogamy

theorem solution (p q : ℕ) (hq : 1 ≤ q) (hqp : q ≤ p) {A B B' : Type*} [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] [Fintype B'] (ρ : Matrix (A × B) (A × B) ℂ)
    (hρ : PQExtendible p q ρ) (𝒟 : MatrixMap B B' ℂ) (h𝒟 : IsChannel 𝒟) :
    PQExtendible p q ((MatrixMap.id A ℂ ⊗ₖₘ 𝒟) ρ) := by
  obtain ⟨m, σ, hσ, hS⟩ := hρ
  refine ⟨m, σ, hσ, fun S hcard => ?_⟩
  obtain ⟨R, hR, hRρ⟩ := hS S hcard
  refine ⟨𝒟 ∘ₗ R, ⟨hR.1.comp h𝒟.1, hR.2.comp h𝒟.2⟩, ?_⟩
  have key : (MatrixMap.id A ℂ ⊗ₖₘ (𝒟 ∘ₗ R)) =
      (MatrixMap.id A ℂ ⊗ₖₘ 𝒟) ∘ₗ (MatrixMap.id A ℂ ⊗ₖₘ R) := by
    have h := kron_comp_distrib (MatrixMap.id A ℂ) (MatrixMap.id A ℂ) R 𝒟
    exact h
  rw [key, LinearMap.comp_apply, hRρ]
