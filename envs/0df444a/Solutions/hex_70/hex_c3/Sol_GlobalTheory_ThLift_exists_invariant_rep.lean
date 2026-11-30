-- Prove2me | solution 1 for GlobalTheory.ThLift.exists_invariant_rep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T12:40:12.209579+00:00
-- url     : https://prove2.me/submissions/a3ddfaf3-2630-476c-a546-1680fab00e91

import Mathlib
import Definitions.hex_6c.hex_f3.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsRootOfIsAlgClosed
import Definitions.hex_ea.hex_7a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EeProd
import Definitions.hex_d8.hex_52.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TowerUnitClassModPrimePowProperties
import Definitions.hex_54.hex_22.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsInvariantLift
import Theorems.hex_8c.hex_d5.Thm_GlobalTheory_ThLift_hilbert_ninety
import Theorems.hex_72.hex_05.Thm_GlobalTheory_ThLift_exists_cocycle

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.KZ GlobalTheory.CyclotomicQExpansion GlobalTheory.Glue
open scoped MatrixGroups
open GlobalTheory GlobalTheory.ThLift
namespace GlobalTheory.ThLift
theorem _root_.solution (Ω K Γ : Type) [Field Ω] [IsAlgClosed Ω] [Field K] [Algebra Ω K] [Group Γ]
    (ρ : Γ →* (K ≃ₐ[Ω] K)) (Δ : Subgroup Γ) [Δ.FiniteIndex] (σ : K ≃ₐ[Ω] K) (m : ℕ) (hm : Odd m)
    (f : K) (hf : f ≠ 0) (hfΔ : ∀ δ ∈ Δ, ρ δ f = f)
    (hh : ∀ γ : Γ, ∃ h : K, (∀ δ ∈ Δ, ρ δ h = h) ∧ ρ γ f = f * h ^ m)
    (hc : ∀ x : K, (∀ δ ∈ Δ, ρ δ x = x) → ∀ γ : Γ, σ (ρ γ x) = ρ γ (σ x))
    (k : K) (hk : σ f * f = k ^ m) (Δ₂ : Subgroup Γ) [Δ₂.FiniteIndex] (hkΔ : ∀ δ ∈ Δ₂, ρ δ k = k) :
    ∃ u : K, u ≠ 0 ∧ ∀ γ : Γ, ρ γ (f * u ^ m) = f * u ^ m := by
  obtain ⟨c, c0, cm, cf, c1⟩ := exists_cocycle ρ σ hm hf
    (fun γ => by obtain ⟨h, h1, h2⟩ := hh γ; exact ⟨h, hc h h1, h2⟩) (hc f hfΔ) hk
  obtain ⟨y, y0, hy⟩ := hilbert_ninety Ω K Γ ρ (Δ ⊓ Δ₂) c c0 cm (fun γ hγ =>
    c1 γ (hγ f fun δ hδ => hfΔ δ hδ.1) (hγ k fun δ hδ => hkΔ δ hδ.2))
  refine ⟨y, y0, fun γ => ?_⟩
  rw [map_mul, map_pow, cf, mul_assoc, ← mul_pow, hy]
end GlobalTheory.ThLift
