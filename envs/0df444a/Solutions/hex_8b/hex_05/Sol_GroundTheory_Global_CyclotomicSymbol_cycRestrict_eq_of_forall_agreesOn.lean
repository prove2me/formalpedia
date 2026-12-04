-- Prove2me | solution 1 for GroundTheory.Global.CyclotomicSymbol.cycRestrict_eq_of_forall_agreesOn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T08:12:08.701712+00:00
-- url     : https://prove2.me/submissions/4a9a6b53-679f-466c-83b2-2edec000b126

import Mathlib
import Definitions.hex_87.hex_11.Def_GroundTheory_GlobalFields_NormResidueSymbol_CyclotomicCompositum
import Definitions.hex_75.hex_83.Def_GroundTheory_GlobalFields_IdeleGroups_NormOneCompact
import Definitions.hex_85.hex_5e.Def_GroundTheory_GlobalFields_CyclotomicCharacters_Degree
import Definitions.hex_33.hex_15.Def_GroundTheory_GlobalFields_NormResidueSymbol_RationalContinuous
import Definitions.hex_23.hex_d9.Def_GroundTheory_GlobalFields_NormResidueSymbol_CyclotomicImage
import Theorems.hex_43.hex_b8.Thm_GroundTheory_Global_Cyclotomic_mem_fixingSubgroup_adjoin_iff
import Theorems.hex_a7.hex_f9.Thm_GroundTheory_LocalField_FormalGroup_Hom_one_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open NumberField IntermediateField IdeleGroup
open scoped GroundTheory.LocalField.Abstract
local notation "ℚ̄" => AlgebraicClosure ℚ
noncomputable section
open GroundTheory.Global.CyclotomicSymbol
open FiniteSubfield RationalSymbol _root_.GroundTheory.Global.Cyclotomic
namespace GroundTheory.Global.CyclotomicSymbol
theorem _root_.solution {g : ℚ̄ ≃ₐ[ℚ] ℚ̄} {τ : maxCyclotomic ≃ₐ[ℚ] maxCyclotomic}
    (h : ∀ m, AgreesOn m g τ) : cycRestrict g = τ := by
  obtain ⟨σ, rfl⟩ := cycRestrict_surjective τ
  have hfix : σ⁻¹ * g ∈ maxCyclotomic.fixingSubgroup := by
    rw [maxCyclotomic, mem_fixingSubgroup_adjoin_iff]
    rintro ζ ⟨n, hn, hζ⟩
    have h1 := h ⟨n, hn⟩ ζ (subset_adjoin ℚ _ hζ)
    rw [coe_cycRestrict_apply] at h1
    rw [AlgEquiv.mul_apply, h1, ← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply]
  refine AlgEquiv.ext fun y ↦ Subtype.ext ?_
  rw [coe_cycRestrict_apply, coe_cycRestrict_apply]
  have h2 := (IntermediateField.mem_fixingSubgroup_iff _ _).1 hfix y y.2
  calc g y = σ ((σ⁻¹ * g) y) := by rw [← AlgEquiv.mul_apply, mul_inv_cancel_left]
    _ = σ y := by rw [h2]
end GroundTheory.Global.CyclotomicSymbol
