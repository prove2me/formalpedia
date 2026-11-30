-- Prove2me | solution 1 for GroundTheory.BlockD.SatakeBound.isCosetRep_congr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-30T15:47:41.147401+00:00
-- url     : https://prove2.me/submissions/aab24950-5745-4d00-b37b-e6d1e3a2a2de

import Mathlib
import Definitions.hex_b0.hex_17.Def_Formalism_UnipotentAdelicQuotients_ThmBInSatake
import Definitions.hex_dc.hex_5b.Def_GroundTheory_IdeleRoots_TorusPowers_SatakeBoundGroup
import Definitions.hex_9f.hex_43.Def_GroundTheory_IdeleRoots_TorusPowers_SatakeBoundReps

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
open GroundTheory GroundTheory.BlockD
open GroundTheory.BlockD.SatakeBound
open HeckeCharacterZeroLocus.ThmBIn
variable {G : Type} [Group G] {K : Subgroup G} {α : G} {R : Finset G}
namespace GroundTheory.BlockD.SatakeBound
theorem _root_.solution (h : IsCosetRep (K : Set G) α R) {k₁ k₂ : G} (h₁ : k₁ ∈ K) (h₂ : k₂ ∈ K) :
    IsCosetRep (K : Set G) (k₁ * α * k₂) R := by
  obtain ⟨hR, hx⟩ := h
  refine ⟨fun γ hγ => ?_, fun x hx' => hx x ?_⟩
  · obtain ⟨a, ha, b, hb, rfl⟩ := hR γ hγ
    exact ⟨a * k₁⁻¹, K.mul_mem ha (K.inv_mem h₁), k₂⁻¹ * b, K.mul_mem (K.inv_mem h₂) hb, by group⟩
  · obtain ⟨a, ha, b, hb, rfl⟩ := hx'
    exact ⟨a * k₁, K.mul_mem ha h₁, k₂ * b, K.mul_mem h₂ hb, by group⟩
end GroundTheory.BlockD.SatakeBound
