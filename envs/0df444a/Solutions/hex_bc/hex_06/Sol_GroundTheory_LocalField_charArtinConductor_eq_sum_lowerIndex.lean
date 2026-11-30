-- Prove2me | solution 1 for GroundTheory.LocalField.charArtinConductor_eq_sum_lowerIndex
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T08:07:34.338139+00:00
-- url     : https://prove2.me/submissions/aed66d53-5868-4897-8cb7-933fee5c5e0e

import Mathlib
import Definitions.hex_2a.hex_25.Def_GroundTheory_LocalFields_DifferentGalois
import Definitions.hex_c1.hex_b6.Def_GroundTheory_LocalFields_ArtinConductor
import Theorems.hex_27.hex_13.Thm_GroundTheory_LocalField_sum_mul_artinCharacter
import Theorems.hex_92.hex_7c.Thm_GroundTheory_LocalField_card_aut_eq_card_lowerRamificationGroup_zero_mul
import Theorems.hex_2d.hex_b8.Thm_GroundTheory_LocalField_residueDegree_pos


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
open ValuativeRel Module Representation
variable {K L : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [Algebra K L] [ValuativeExtension K L] [FiniteDimensional K L]
variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
namespace GroundTheory.LocalField
theorem _root_.solution [IsGalois K L] (χ : (L ≃ₐ[K] L) → ℂ) :
    charArtinConductor K L χ = (Nat.card (lowerRamificationGroup K L 0) : ℂ)⁻¹ *
      ∑ σ : L ≃ₐ[K] L, ((lowerIndex K L σ).toNat : ℂ) * (χ 1 - χ σ) := by
  have hf : (residueDegree K L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (residueDegree_pos K L).ne'
  rw [charArtinConductor, sum_mul_artinCharacter, card_aut_eq_card_lowerRamificationGroup_zero_mul]
  push_cast
  rw [mul_inv, mul_assoc, ← mul_assoc (residueDegree K L : ℂ)⁻¹, inv_mul_cancel₀ hf, one_mul]
end GroundTheory.LocalField
