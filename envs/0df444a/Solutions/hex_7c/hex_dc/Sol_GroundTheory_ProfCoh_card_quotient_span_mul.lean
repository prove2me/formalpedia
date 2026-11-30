-- Prove2me | solution 1 for GroundTheory.ProfCoh.card_quotient_span_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T10:45:50.444511+00:00
-- url     : https://prove2.me/submissions/707e1e69-0b24-44ff-9bac-f561ce9dd5f1

import Mathlib
import Definitions.hex_41.hex_30.Def_GroundTheory_LocalFields_Integers
import Definitions.hex_91.hex_14.Def_GroundTheory_LocalFields_LubinTateTorsion
import Definitions.hex_69.hex_93.Def_GroundTheory_ProfiniteCohomology_LocalEulerCharacteristic_MainCount
import Theorems.hex_ca.hex_7a.Thm_GroundTheory_LocalField_FormalGroup_card_quotient_span_pow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.ProfCoh
open GroundTheory.LocalField ValuativeRel
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
namespace GroundTheory.ProfCoh
theorem _root_.solution {a b : 𝒪[K]} (ha : a ≠ 0) (hb : b ≠ 0) :
    Nat.card (𝒪[K] ⧸ Ideal.span {a * b}) =
      Nat.card (𝒪[K] ⧸ Ideal.span {a}) * Nat.card (𝒪[K] ⧸ Ideal.span {b}) := by
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[K]
  obtain ⟨i, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ha hπ
  obtain ⟨j, w, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hb hπ
  have key : ∀ (v : 𝒪[K]ˣ) (n : ℕ), Ideal.span {(v : 𝒪[K]) * π ^ n} = Ideal.span {π ^ n} :=
    fun v n => Ideal.span_singleton_mul_left_unit v.isUnit _
  have hab : (u : 𝒪[K]) * π ^ i * ((w : 𝒪[K]) * π ^ j) =
      ((u * w : 𝒪[K]ˣ) : 𝒪[K]) * π ^ (i + j) := by
    push_cast
    ring
  rw [hab, key, key, key, FormalGroup.card_quotient_span_pow hπ, FormalGroup.card_quotient_span_pow hπ,
    FormalGroup.card_quotient_span_pow hπ, pow_add]
end GroundTheory.ProfCoh
