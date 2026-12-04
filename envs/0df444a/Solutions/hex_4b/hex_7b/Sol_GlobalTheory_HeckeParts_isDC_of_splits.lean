-- Prove2me | solution 1 for GlobalTheory.HeckeParts.isDC_of_splits
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T18:43:08.140806+00:00
-- url     : https://prove2.me/submissions/9ce84ccf-bd9e-4350-87c1-1d0ac93aab07

import Mathlib
import Definitions.hex_a3.hex_05.Def_Formalism_LocalToGlobal_IndefiniteReal_Bridge
import Definitions.hex_38.hex_98.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsDCOfMemDoubleCoset
import Definitions.hex_41.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsAntiInvolutionOfChars
import Definitions.hex_12.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NormalFamilyOrthogonalDecomposition
import Definitions.hex_03.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DcOpCommOfCommute
import Theorems.hex_d0.hex_1a.Thm_GlobalTheory_HeckeParts_Splits_self
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.IndefR.Bridge Formalism.L2.Col
open GlobalTheory GlobalTheory.HeckeParts
variable {G : Type} [Group G] {J Q L : Subgroup G}
namespace GlobalTheory.HeckeParts
theorem _root_.solution (hs : Splits Q J L) (hJ : J ≤ Q) {x : G} (hx : x ∈ L) {A : Finset G} (hA : ∀ a ∈ A, a ∈ L)
    {K : Set G} (hK : ∀ g, g ∈ K ↔ g ∈ J ∧ g ∈ L) (h1 : ∀ γ ∈ A, ∃ k₁ ∈ K, ∃ k₂ ∈ K, γ = k₁ * x * k₂)
    (h2 : ∀ y, (∃ k₁ ∈ K, ∃ k₂ ∈ K, y = k₁ * x * k₂) → ∃! γ, γ ∈ A ∧ γ⁻¹ * y ∈ K) : IsDC J x A := by
  refine ⟨fun a ha => ?_, ?_⟩
  · obtain ⟨k₁, h₁, k₂, h₂, e⟩ := h1 a ha
    exact ⟨⟨k₁, ((hK _).1 h₁).1⟩, ⟨k₂, ((hK _).1 h₂).1⟩, e⟩
  · rintro g ⟨k, k', rfl⟩
    obtain ⟨k₁, h₁, k₂, h₂, hL, e, hc⟩ := hs.self hJ k k.2
    have key : ∀ a : G, a⁻¹ * ((k : G) * x * k') = a⁻¹ * (k₁ * x * 1) * (k₂ * k') := by
      intro a
      rw [e, mul_assoc k₁ k₂ x, (hc x hx).eq]; group
    have hm : k₂ * (k' : G) ∈ J := J.mul_mem h₂ k'.2
    refine (existsUnique_congr fun a => and_congr_right fun ha => ?_).1
      (h2 _ ⟨k₁, (hK _).2 ⟨h₁, hL⟩, 1, (hK _).2 ⟨J.one_mem, L.one_mem⟩, rfl⟩)
    rw [key, J.mul_mem_cancel_right hm, hK]
    exact and_iff_left (L.mul_mem (L.inv_mem (hA a ha)) (L.mul_mem (L.mul_mem hL hx) L.one_mem))
end GlobalTheory.HeckeParts
