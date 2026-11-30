-- Prove2me | solution 1 for GroundTheory.LocalField.of_abelianRestrict_localReciprocityLimit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T10:29:31.284128+00:00
-- url     : https://prove2.me/submissions/13d26e75-0e2d-4b5d-988a-2ccfb5a48834

import Mathlib
import Definitions.hex_ea.hex_7c.Def_GroundTheory_LocalFields_LocalReciprocityFinite
import Definitions.hex_b1.hex_df.Def_GroundTheory_LocalFields_LocalReciprocityUniversal
import Theorems.hex_42.hex_03.Thm_GroundTheory_LocalField_abelianRestrict_topAbelianizationEquiv
import Theorems.hex_1f.hex_d7.Thm_GroundTheory_LocalField_localReciprocityLimit_baseUnitsEquiv
import Theorems.hex_99.hex_8e.Thm_GroundTheory_LocalField_Abstract_ClassFieldData_abelianizationRestrict_reciprocityLimit
import Theorems.hex_ba.hex_d0.Thm_GroundTheory_LocalField_Abstract_ClassFieldData_reciprocityAbEquiv_of
import Theorems.hex_34.hex_2a.Thm_GroundTheory_LocalField_Abstract_ClassFieldData_reciprocityAbelianEquiv_apply
import Theorems.hex_bc.hex_e9.Thm_GroundTheory_LocalField_isDiscreteModule_units
import Theorems.hex_10.hex_a8.Thm_GroundTheory_LocalField_localReciprocity_symm_mk_baseUnitsEquiv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.LocalField
open Abstract ValuativeRel
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {Ω : Type*} [Field Ω] [Algebra K Ω] [IsSepClosure K Ω]
namespace GroundTheory.LocalField
theorem _root_.solution (L : IntermediateField K Ω) [FiniteDimensional K L]
    [IsGalois K L] [IsMulCommutative (L ≃ₐ[K] L)] (x : Kˣ) :
    Abelianization.of (abelianRestrict L (localReciprocityLimit K Ω x)) =
      (localReciprocity L).symm (x : Kˣ ⧸ (normUnits K L).range) := by
  haveI := isDiscreteModule_units (K := K) (Ω := Ω)
  obtain ⟨a, rfl⟩ := (baseUnitsEquiv (K := K) (Ω := Ω)).surjective x
  have hM := isAbelianExtension_fixingOpenSubgroup L
  rw [localReciprocityLimit_baseUnitsEquiv, abelianRestrict_topAbelianizationEquiv,
    (localClassFieldData K Ω).abelianizationRestrict_reciprocityLimit _ hM,
    localReciprocity_symm_mk_baseUnitsEquiv]
  set q := ((localClassFieldData K Ω).reciprocityAbelianEquiv (classFieldAxiom_units K Ω) hM).symm
    (a : tateZero Ωˣ _ _) with hq
  have e : ((localClassFieldData K Ω).reciprocityAbEquiv (le_top : fixingOpenSubgroup L ≤ ⊤)
      (classFieldAxiom_units K Ω)).symm (a : tateZero Ωˣ _ _) = Abelianization.of q := by
    rw [MulEquiv.symm_apply_eq, ClassFieldData.reciprocityAbEquiv_of, hq,
      ← (localClassFieldData K Ω).reciprocityAbelianEquiv_apply (classFieldAxiom_units K Ω) hM,
      MulEquiv.apply_symm_apply]
  rw [e]
  rfl
end GroundTheory.LocalField
