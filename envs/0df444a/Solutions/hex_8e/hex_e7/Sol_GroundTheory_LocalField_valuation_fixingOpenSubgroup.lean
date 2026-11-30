-- Prove2me | solution 1 for GroundTheory.LocalField.valuation_fixingOpenSubgroup
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T14:29:00.831852+00:00
-- url     : https://prove2.me/submissions/18b49b9a-9cb5-4075-be30-b7a055f6efbe

import Mathlib
import Definitions.hex_d9.hex_c5.Def_GroundTheory_LocalFields_LocalArtinUniqueness
import Definitions.hex_94.hex_b1.Def_GroundTheory_LocalFields_LocalReciprocityLimitAbstract
import Definitions.hex_d8.hex_f3.Def_GroundTheory_LocalFields_LocalArtinBaseChange
import Theorems.hex_81.hex_af.Thm_GroundTheory_LocalField_Abstract_ClassFieldData_valuation_pow
import Theorems.hex_82.hex_77.Thm_GroundTheory_LocalField_baseUnitsEquiv_norm
import Theorems.hex_cd.hex_13.Thm_GroundTheory_LocalField_coe_normUnits
import Theorems.hex_5b.hex_85.Thm_GroundTheory_LocalField_inertiaDegree_unramifiedDegree_fixingSubgroup
import Theorems.hex_2f.hex_0e.Thm_GroundTheory_LocalField_localClassFieldData_deg
import Theorems.hex_45.hex_73.Thm_GroundTheory_LocalField_localClassFieldData_val
import Theorems.hex_d5.hex_b2.Thm_GroundTheory_LocalField_ord_norm
import Theorems.hex_2d.hex_b8.Thm_GroundTheory_LocalField_residueDegree_pos
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
attribute [local simp] GroundTheory.LocalField.coe_normUnits
attribute [local simp] GroundTheory.LocalField.localClassFieldData_deg
attribute [local simp] GroundTheory.LocalField.localClassFieldData_val



set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.LocalField
open Abstract ValuativeRel
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {Ω : Type*} [Field Ω] [ValuativeRel Ω] [TopologicalSpace Ω] [IsValuativeTopology Ω]
  [Algebra K Ω] [ValuativeExtension K Ω] [IsSepClosure K Ω]
variable (E : IntermediateField K Ω) [FiniteDimensional K E]
namespace GroundTheory.LocalField
theorem _root_.solution
    (a : fixedModule Ωˣ ((fixingOpenSubgroup E : OpenSubgroup (Ω ≃ₐ[K] Ω)) : Subgroup (Ω ≃ₐ[K] Ω))) :
    (localClassFieldData K Ω).valuation (fixingOpenSubgroup E) a =
      Multiplicative.ofAdd ((ord ((unitsEquivFixingOpen K E a : Eˣ) : E) : ℤ) : ℤ̂) := by
  have : IsSepClosed Ω := IsSepClosure.sep_closed K
  have hf : residueDegree K E ≠ 0 := (residueDegree_pos K E).ne'
  have h := (localClassFieldData K Ω).valuation_pow (fixingOpenSubgroup E) a
  have hi : inertiaDegree (unramifiedDegree K Ω)
      ((fixingOpenSubgroup E : OpenSubgroup (Ω ≃ₐ[K] Ω)) : Subgroup (Ω ≃ₐ[K] Ω)) = residueDegree K E :=
    inertiaDegree_unramifiedDegree_fixingSubgroup E
  rw [localClassFieldData_deg, hi, localClassFieldData_val, localValuation_apply] at h
  have : (E.fixingSubgroup.subgroupOf ⊤).FiniteIndex :=
    inferInstanceAs (((fixingOpenSubgroup E : Subgroup (Ω ≃ₐ[K] Ω)).subgroupOf
      ((⊤ : OpenSubgroup (Ω ≃ₐ[K] Ω)) : Subgroup (Ω ≃ₐ[K] Ω))).FiniteIndex)
  erw [baseUnitsEquiv_norm E a] at h
  rw [← Abstract.ProfiniteInteger.pow_left_inj hf, h]
  apply Multiplicative.toAdd.injective
  rw [toAdd_ordUnitsHom, coe_normUnits, ord_norm, toAdd_pow, toAdd_ofAdd, Int.cast_mul,
    Int.cast_natCast, nsmul_eq_mul]
  rfl
end GroundTheory.LocalField
