-- Prove2me | solution 1 for GroundTheory.LocalField.FormalGroup.exists_card_residueField_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T08:42:13.981652+00:00
-- url     : https://prove2.me/submissions/6719b6b1-a8f6-40eb-9377-763034791d80

import Mathlib
import Definitions.hex_f6.hex_70.Def_GroundTheory_LocalFields_LubinTatePoints
import Definitions.hex_50.hex_55.Def_GroundTheory_LocalFields_Eisenstein
import Definitions.hex_91.hex_14.Def_GroundTheory_LocalFields_LubinTateTorsion

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.LocalField
open ValuativeRel Polynomial
open GroundTheory.LocalField.FormalGroup
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
variable {L : Type*} [Field L] [ValuativeRel L] [Algebra K L] [ValuativeExtension K L]
variable {π : 𝒪[K]}
namespace GroundTheory.LocalField.FormalGroup
theorem _root_.solution (hπ : Irreducible π) :
    ∃ c : 𝒪[K], (Nat.card 𝓀[K] : 𝒪[K]) = π * c := by
  have h : (Nat.card 𝓀[K] : 𝒪[K]) ∈ IsLocalRing.maximalIdeal 𝒪[K] := by
    rw [← IsLocalRing.residue_eq_zero_iff, map_natCast]
    have := Fintype.ofFinite 𝓀[K]
    rw [Nat.card_eq_fintype_card]
    exact FiniteField.cast_card_eq_zero 𝓀[K]
  rw [hπ.maximalIdeal_eq, Ideal.mem_span_singleton] at h
  exact h
end GroundTheory.LocalField.FormalGroup
