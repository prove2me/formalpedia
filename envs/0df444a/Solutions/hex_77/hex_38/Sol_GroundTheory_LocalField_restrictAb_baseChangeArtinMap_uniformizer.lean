-- Prove2me | solution 1 for GroundTheory.LocalField.restrictAb_baseChangeArtinMap_uniformizer
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T09:05:14.626694+00:00
-- url     : https://prove2.me/submissions/d8fc64ba-b3c9-45fd-b751-0fb8e2ce2804

import Mathlib
import Definitions.hex_d9.hex_c5.Def_GroundTheory_LocalFields_LocalArtinUniqueness
import Definitions.hex_94.hex_b1.Def_GroundTheory_LocalFields_LocalReciprocityLimitAbstract
import Definitions.hex_d8.hex_f3.Def_GroundTheory_LocalFields_LocalArtinBaseChange
import Theorems.hex_6b.hex_d3.Thm_GroundTheory_LocalField_restrictScalarsHom_apply
import Theorems.hex_20.hex_2a.Thm_GroundTheory_LocalField_fixingSubgroupHomeomorph_apply
import Theorems.hex_7a.hex_19.Thm_GroundTheory_LocalField_relDeg_fixingOpenSubgroup
import Theorems.hex_8e.hex_e7.Thm_GroundTheory_LocalField_valuation_fixingOpenSubgroup
import Theorems.hex_73.hex_85.Thm_P2M_GroundTheory_LocalField_extendScalars_restrictScalars__981e08748a96
import Theorems.hex_1c.hex_fa.Thm_GroundTheory_LocalField_baseChangeArtinMap_apply
import Theorems.hex_c8.hex_5e.Thm_GroundTheory_LocalField_isAbelianExtension_fixingOpenSubgroup_of_le
import Theorems.hex_c2.hex_a8.Thm_GroundTheory_LocalField_abelianization_of_injective_of_comm
import Theorems.hex_10.hex_a7.Thm_GroundTheory_Global_cycSub_apply
import Theorems.hex_2b.hex_db.Thm_GroundTheory_Global_normHom_apply
import Theorems.hex_49.hex_7e.Thm_GroundTheory_Global_piRep_apply
import Theorems.hex_fa.hex_dc.Thm_GroundTheory_GroupCoh_restrictEnd_apply
import Theorems.hex_99.hex_8e.Thm_GroundTheory_LocalField_Abstract_ClassFieldData_abelianizationRestrict_reciprocityLimit
import Theorems.hex_ba.hex_d0.Thm_GroundTheory_LocalField_Abstract_ClassFieldData_reciprocityAbEquiv_of
import Theorems.hex_80.hex_42.Thm_GroundTheory_LocalField_Abstract_ClassFieldData_reciprocityAbEquiv_symm_of_unramified_of_valuation
import Theorems.hex_34.hex_2a.Thm_GroundTheory_LocalField_Abstract_ClassFieldData_reciprocityAbelianEquiv_apply
import Theorems.hex_25.hex_91.Thm_GroundTheory_LocalField_Abstract_ClassFieldData_relDeg_eq_iff
import Theorems.hex_c7.hex_ec.Thm_GroundTheory_LocalField_Abstract_IsAbelianExtension_isMulCommutative
import Theorems.hex_45.hex_d3.Thm_GroundTheory_LocalField_Abstract_IsAbelianExtension_normal
import Theorems.hex_a3.hex_6a.Thm_GroundTheory_LocalField_Abstract_TateModel_normal
import Theorems.hex_8c.hex_8a.Thm_GroundTheory_LocalField_Abstract_coe_conjHom
import Theorems.hex_e1.hex_3d.Thm_GroundTheory_LocalField_Abstract_cosetConj_mk
import Theorems.hex_52.hex_33.Thm_GroundTheory_LocalField_Abstract_limitConj_mk
import Theorems.hex_fc.hex_08.Thm_GroundTheory_LocalField_FormalGroup_Iso_ofIsUnit_hom
import Theorems.hex_a7.hex_ef.Thm_GroundTheory_LocalField_IsUnramifiedSubextension_isGalois
import Theorems.hex_83.hex_b3.Thm_GroundTheory_LocalField_StableFiltration_coe_smul_F
import Theorems.hex_25.hex_45.Thm_GroundTheory_LocalField_abelianRestrict_mk
import Theorems.hex_b2.hex_95.Thm_GroundTheory_LocalField_coe_conjUnits
import Theorems.hex_d2.hex_83.Thm_GroundTheory_LocalField_coe_homeomorphOfIsAlgebraic
import Theorems.hex_cd.hex_13.Thm_GroundTheory_LocalField_coe_normUnits
import Theorems.hex_09.hex_a4.Thm_GroundTheory_LocalField_coe_smul_integerUnits
import Theorems.hex_21.hex_09.Thm_GroundTheory_LocalField_galoisEquivResidue_apply
import Theorems.hex_d9.hex_5d.Thm_GroundTheory_LocalField_integerToCompleted_apply
import Theorems.hex_74.hex_f0.Thm_GroundTheory_LocalField_isAbelianGalois_of_le_maximalAbelianExtension
import Theorems.hex_bc.hex_e9.Thm_GroundTheory_LocalField_isDiscreteModule_units
import Theorems.hex_2f.hex_0e.Thm_GroundTheory_LocalField_localClassFieldData_deg
import Theorems.hex_45.hex_73.Thm_GroundTheory_LocalField_localClassFieldData_val
import Theorems.hex_04.hex_b8.Thm_GroundTheory_LocalField_localClassFieldTheory_deg
import Theorems.hex_83.hex_4a.Thm_GroundTheory_LocalField_localClassFieldTheory_val
import Theorems.hex_fe.hex_f8.Thm_GroundTheory_LocalField_maximalUnramifiedExtensionGaloisEquiv_apply
import Theorems.hex_7f.hex_bf.Thm_GroundTheory_LocalField_mem_maximalUnramifiedExtension_iff
import Theorems.hex_70.hex_f9.Thm_GroundTheory_LocalField_ord_zero
import Theorems.hex_32.hex_4f.Thm_GroundTheory_LocalField_residueAlgEquiv_residue
import Theorems.hex_1d.hex_04.Thm_GroundTheory_LocalField_restrictAb_apply
import Theorems.hex_7e.hex_1a.Thm_GroundTheory_LocalField_restrictNormal_eq_maximalUnramifiedExtensionFrobenius_iff
import Theorems.hex_86.hex_6a.Thm_GroundTheory_LocalField_rootEval_C
import Theorems.hex_82.hex_ae.Thm_GroundTheory_LocalField_rootEval_X
import Theorems.hex_18.hex_0b.Thm_GroundTheory_LocalField_unitsEquivResidueProd_fst
import Theorems.hex_35.hex_67.Thm_GroundTheory_LocalField_unitsEquivResidueProd_symm_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
attribute [local simp] GroundTheory.Global.cycSub_apply
attribute [local simp] GroundTheory.Global.normHom_apply
attribute [local simp] GroundTheory.Global.piRep_apply
attribute [local simp] GroundTheory.GroupCoh.restrictEnd_apply
attribute [local simp] GroundTheory.LocalField.Abstract.coe_conjHom
attribute [local simp] GroundTheory.LocalField.Abstract.cosetConj_mk
attribute [local simp] GroundTheory.LocalField.Abstract.limitConj_mk
attribute [local simp] GroundTheory.LocalField.FormalGroup.Iso.ofIsUnit_hom
attribute [local simp] GroundTheory.LocalField.StableFiltration.coe_smul_F
attribute [local simp] GroundTheory.LocalField.abelianRestrict_mk
attribute [local simp] GroundTheory.LocalField.coe_conjUnits
attribute [local simp] GroundTheory.LocalField.coe_homeomorphOfIsAlgebraic
attribute [local simp] GroundTheory.LocalField.coe_normUnits
attribute [local simp] GroundTheory.LocalField.coe_smul_integerUnits
attribute [local simp] GroundTheory.LocalField.galoisEquivResidue_apply
attribute [local simp] GroundTheory.LocalField.integerToCompleted_apply
attribute [local simp] GroundTheory.LocalField.localClassFieldData_deg
attribute [local simp] GroundTheory.LocalField.localClassFieldData_val
attribute [local simp] GroundTheory.LocalField.localClassFieldTheory_deg
attribute [local simp] GroundTheory.LocalField.localClassFieldTheory_val
attribute [local simp] GroundTheory.LocalField.maximalUnramifiedExtensionGaloisEquiv_apply
attribute [local simp] GroundTheory.LocalField.ord_zero
attribute [local simp] GroundTheory.LocalField.residueAlgEquiv_residue
attribute [local simp] GroundTheory.LocalField.rootEval_C
attribute [local simp] GroundTheory.LocalField.rootEval_X
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_fst
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_symm_apply


attribute [local simp] GroundTheory.LocalField.restrictScalarsHom_apply
attribute [local simp] GroundTheory.LocalField.fixingSubgroupHomeomorph_apply

set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.LocalField
open Abstract ValuativeRel
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {Ω : Type*} [Field Ω] [ValuativeRel Ω] [TopologicalSpace Ω] [IsValuativeTopology Ω]
  [Algebra K Ω] [ValuativeExtension K Ω] [IsSepClosure K Ω]
  (E : IntermediateField K Ω) [FiniteDimensional K E]
attribute [local instance] isDiscreteModule_units
namespace GroundTheory.LocalField
theorem _root_.solution {ϖ : Eˣ} (hϖ : ord (ϖ : E) = 1) :
    restrictAb (maximalUnramifiedExtension E Ω) maximalUnramifiedExtension_le_maximalAbelianExtension
      (baseChangeArtinMap K E ϖ) = maximalUnramifiedExtensionFrobenius E Ω := by
  have : IsSepClosed Ω := IsSepClosure.sep_closed K
  ext ⟨y, hy⟩
  obtain ⟨E', hE', hyE'⟩ := (mem_maximalUnramifiedExtension_iff (K := E)).1 hy
  obtain ⟨F, h, rfl⟩ : ∃ (F : IntermediateField K Ω) (h : E ≤ F),
      E' = IntermediateField.extendScalars h :=
    ⟨_, _, (extendScalars_restrictScalars' E E').symm⟩
  have := hE'.1
  have := hE'.isGalois
  have hEur := hE'.le_maximalUnramifiedExtension
  have : IsAbelianGalois E (IntermediateField.extendScalars h) :=
    isAbelianGalois_of_le_maximalAbelianExtension _
      (hEur.trans maximalUnramifiedExtension_le_maximalAbelianExtension)
  have : FiniteDimensional K F :=
    (FiniteDimensional.trans K E (IntermediateField.extendScalars h) :)
  have hUV := isAbelianExtension_fixingOpenSubgroup_of_le h
  have := hUV.normal
  have hmc := hUV.isMulCommutative

  set σ₀ : ((fixingOpenSubgroup E : OpenSubgroup (Ω ≃ₐ[K] Ω)) : Subgroup (Ω ≃ₐ[K] Ω)) :=
    (fixingSubgroupHomeomorph E).symm ((maximalUnramifiedExtensionFrobenius E Ω).liftNormal Ω) with hσ₀
  have hφ : (localClassFieldData K Ω).relDeg (fixingOpenSubgroup E) σ₀ = Multiplicative.ofAdd 1 := by
    rw [relDeg_fixingOpenSubgroup, hσ₀, ContinuousMulEquiv.apply_symm_apply]
    exact (restrictNormal_eq_maximalUnramifiedExtensionFrobenius_iff _).1
      (AlgEquiv.restrict_liftNormal _ _)
  have hu : ((fixingOpenSubgroup E : OpenSubgroup (Ω ≃ₐ[K] Ω)) : Subgroup (Ω ≃ₐ[K] Ω)) ⊓
      (localClassFieldData K Ω).deg.ker ≤ (fixingOpenSubgroup F : Subgroup (Ω ≃ₐ[K] Ω)) := by
    rintro τ ⟨hτU, hτ⟩
    replace hτ : (localClassFieldData K Ω).deg τ = 1 := hτ
    have h1 : (localClassFieldData K Ω).relDeg (fixingOpenSubgroup E) ⟨τ, hτU⟩ = 1 := by
      rw [ClassFieldData.relDeg_eq_iff, one_pow]
      exact hτ
    rw [relDeg_fixingOpenSubgroup, unramifiedDegree_eq_one_iff] at h1
    rw [coe_fixingOpenSubgroup, IntermediateField.mem_fixingSubgroup_iff]
    intro z hz
    have hz' : z ∈ maximalUnramifiedExtension E Ω := hEur ((IntermediateField.mem_extendScalars h).2 hz)
    have := (ker_unramifiedDegree (K := E) (Ω := Ω)) ▸ (MonoidHom.mem_ker.2
      ((unramifiedDegree_eq_one_iff _).2 h1))
    exact (IntermediateField.mem_fixingSubgroup_iff _ _).1 this z hz'
  set a := (unitsEquivFixingOpen K E).symm ϖ with ha
  have hval : (localClassFieldData K Ω).valuation (fixingOpenSubgroup E) a =
      Multiplicative.ofAdd ((1 : ℤ) : ℤ̂) := by
    rw [valuation_fixingOpenSubgroup, ha, MulEquiv.apply_symm_apply, hϖ]
  have key := (localClassFieldData K Ω).reciprocityAbEquiv_symm_of_unramified_of_valuation hUV.le
    (classFieldAxiom_units K Ω) hu hφ a 1 hval
  have hq : Abelianization.of (abelianizationRestrict hUV
      ((localClassFieldData K Ω).reciprocityLimit (classFieldAxiom_units K Ω) (fixingOpenSubgroup E) a)) =
      ((localClassFieldData K Ω).reciprocityAbEquiv hUV.le (classFieldAxiom_units K Ω)).symm
        (a : tateZero Ωˣ _ _) := by
    rw [MulEquiv.eq_symm_apply, ClassFieldData.reciprocityAbEquiv_of,
      (localClassFieldData K Ω).abelianizationRestrict_reciprocityLimit (classFieldAxiom_units K Ω) hUV,
      ← (localClassFieldData K Ω).reciprocityAbelianEquiv_apply (classFieldAxiom_units K Ω) hUV,
      MulEquiv.apply_symm_apply]
  rw [key, zpow_one] at hq
  have hq' := abelianization_of_injective_of_comm hq
  obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective
    ((localClassFieldData K Ω).reciprocityLimit (classFieldAxiom_units K Ω) (fixingOpenSubgroup E) a)
  rw [← hg, abelianizationRestrict_mk, QuotientGroup.eq, Subgroup.mem_subgroupOf,
    coe_fixingOpenSubgroup, IntermediateField.mem_fixingSubgroup_iff] at hq'
  have hyF : y ∈ F := (IntermediateField.mem_extendScalars h).1 hyE'
  have e1 := hq' y hyF
  rw [restrictAb_apply, baseChangeArtinMap_apply E ϖ g hg]
  change (g : Ω ≃ₐ[K] Ω) y = _
  have e2 : ((σ₀ : Ω ≃ₐ[K] Ω) y) = ((maximalUnramifiedExtensionFrobenius E Ω
      (⟨y, hy⟩ : maximalUnramifiedExtension E Ω) : maximalUnramifiedExtension E Ω) : Ω) := by
    rw [← fixingSubgroupHomeomorph_apply, hσ₀, ContinuousMulEquiv.apply_symm_apply]
    exact AlgEquiv.liftNormal_commutes _ Ω (⟨y, hy⟩ : maximalUnramifiedExtension E Ω)
  have e3 : (g : Ω ≃ₐ[K] Ω) y = (σ₀ : Ω ≃ₐ[K] Ω) y := by
    have := congrArg (g : Ω ≃ₐ[K] Ω) e1
    rw [Subgroup.coe_mul, Subgroup.coe_inv, AlgEquiv.mul_apply, AlgEquiv.aut_inv,
      AlgEquiv.apply_symm_apply] at this
    exact this.symm
  rw [e3, e2]
end GroundTheory.LocalField
