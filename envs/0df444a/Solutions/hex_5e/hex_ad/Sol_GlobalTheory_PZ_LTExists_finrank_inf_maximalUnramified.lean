-- Prove2me | solution 1 for GlobalTheory.PZ.LTExists.finrank_inf_maximalUnramified
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T18:08:10.614068+00:00
-- url     : https://prove2.me/submissions/cf2b0903-7c88-4ae5-8414-33524da53be8

import Mathlib
import Definitions.hex_95.hex_40.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LtSeries
import Definitions.hex_77.hex_08.Def_GroundTheory_LocalFields_LubinTateLimitGalois
import Definitions.hex_2f.hex_ee.Def_GroundTheory_LocalFields_LubinTateUnramified
import Definitions.hex_59.hex_3e.Def_GroundTheory_LocalFields_KroneckerWeber
import Definitions.hex_a9.hex_82.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FinrankInfMaximalUnramified
import Theorems.hex_ca.hex_97.Thm_GroundTheory_LocalField_FormalGroup_IdealPoint_val_injective
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map
import Theorems.hex_f8.hex_4e.Thm_GroundTheory_LocalField_IsUnramifiedSubextension_ramificationIndex_eq_one
import Theorems.hex_d5.hex_14.Thm_GroundTheory_LocalField_NormalLatticeData_val_injective
import Theorems.hex_32.hex_35.Thm_GroundTheory_LocalField_card_residueField_eq_pow_residueDegree
import Theorems.hex_9e.hex_50.Thm_GroundTheory_LocalField_exists_isPrimitiveRoot_card_residueField_sub_one
import Theorems.hex_28.hex_7b.Thm_GroundTheory_LocalField_isUnramifiedSubextension_adjoin
import Theorems.hex_7f.hex_bf.Thm_GroundTheory_LocalField_mem_maximalUnramifiedExtension_iff
import Theorems.hex_d1.hex_a9.Thm_GroundTheory_LocalField_ramificationIndex_mul_residueDegree
import Theorems.hex_2d.hex_b8.Thm_GroundTheory_LocalField_residueDegree_pos


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ValuativeRel GroundTheory.LocalField GroundTheory.LocalField.FormalGroup IntermediateField
open GlobalTheory GlobalTheory.PZ GlobalTheory.PZ.LTExists
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
variable {Ω : Type} [Field Ω] [ValuativeRel Ω] [TopologicalSpace Ω] [IsValuativeTopology Ω]
  [Algebra F Ω] [ValuativeExtension F Ω] [Algebra.IsAlgebraic F Ω]
namespace GlobalTheory.PZ.LTExists
theorem _root_.solution [IsSepClosed Ω] [CharZero F] (E : IntermediateField F Ω)
    [FiniteDimensional F E] :
    Module.finrank F ↥(E ⊓ maximalUnramifiedExtension F Ω) = residueDegree F E := by
  set M := E ⊓ maximalUnramifiedExtension F Ω with hM
  have hME : M ≤ E := inf_le_left
  haveI : FiniteDimensional F M :=
    Module.Finite.of_injective (IntermediateField.inclusion hME).toLinearMap
      (IntermediateField.inclusion_injective hME)
  apply le_antisymm
  · obtain ⟨x, hx⟩ := Field.exists_primitive_element F M
    have hxM : F⟮(x : Ω)⟯ = M := by
      have := congrArg (IntermediateField.map M.val) hx
      rwa [adjoin_map, Set.image_singleton, ← AlgHom.fieldRange_eq_map, fieldRange_val] at this
    obtain ⟨U, hU, hxU⟩ := mem_maximalUnramifiedExtension_iff.mp x.2.2
    have := hU.1
    have hMU : M ≤ U := hxM ▸ adjoin_simple_le_iff.mpr hxU
    have he : ramificationIndex F M = 1 := by
      have h := ramificationIndex_dvd_of_le hMU
      rw [hU.ramificationIndex_eq_one] at h
      exact Nat.dvd_one.mp h
    rw [← ramificationIndex_mul_residueDegree F M, he, one_mul]
    exact Nat.le_of_dvd (residueDegree_pos F E) (residueDegree_dvd_of_le hME)
  · obtain ⟨ξ, hξ⟩ := exists_isPrimitiveRoot_card_residueField_sub_one (L := E)
    have hξ' : IsPrimitiveRoot ((ξ : E) : Ω) (Nat.card 𝓀[F] ^ residueDegree F E - 1) := by
      rw [← card_residueField_eq_pow_residueDegree F E]
      exact (hξ.map_of_injective (f := (𝒪[E]).subtype) Subtype.val_injective).map_of_injective
        (f := E.val) Subtype.val_injective
    have hf0 : residueDegree F E ≠ 0 := (residueDegree_pos F E).ne'
    rw [← (isUnramifiedSubextension_adjoin hf0 hξ').2]
    exact IntermediateField.finrank_le_of_le_right
      (le_inf (adjoin_simple_le_iff.mpr (ξ : E).2) (adjoin_le_maximalUnramifiedExtension hf0 hξ'))
end GlobalTheory.PZ.LTExists
