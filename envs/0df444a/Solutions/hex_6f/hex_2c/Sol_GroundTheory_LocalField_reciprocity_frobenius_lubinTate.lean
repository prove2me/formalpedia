-- Prove2me | solution 1 for GroundTheory.LocalField.reciprocity_frobenius_lubinTate
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T12:50:36.949636+00:00
-- url     : https://prove2.me/submissions/fc91492c-895b-461d-b6e9-64bb30d2e996

import Mathlib
import Definitions.hex_3b.hex_bf.Def_GroundTheory_LocalFields_LubinTateReciprocity_Descent
import Definitions.hex_24.hex_44.Def_GroundTheory_LocalFields_LocalAxiom
import Definitions.hex_c9.hex_fc.Def_GroundTheory_LocalFields_AbstractLocalReciprocity_ReciprocityMap
import Definitions.hex_d3.hex_d4.Def_GroundTheory_LocalFields_AbstractLocalReciprocity_NormFormula
import Definitions.hex_12.hex_69.Def_GroundTheory_LocalFields_LubinTateReciprocity
import Theorems.hex_a2.hex_43.Thm_GroundTheory_LocalField_coe_unitUniformizerPow_one
import Theorems.hex_0a.hex_b6.Thm_GroundTheory_LocalField_ord_unitUniformizerPow_one
import Theorems.hex_79.hex_2f.Thm_GroundTheory_LocalField_apply_root_eq_psEval
import Theorems.hex_44.hex_4c.Thm_GroundTheory_LocalField_inertiaDegree_unramifiedDegree_top
import Theorems.hex_82.hex_41.Thm_GroundTheory_LocalField_ramificationIndex_fixingSubgroup_lubinTateField
import Theorems.hex_89.hex_ec.Thm_GroundTheory_LocalField_norm_neg_gen_eq_coeff_zero
import Theorems.hex_10.hex_a7.Thm_GroundTheory_Global_cycSub_apply
import Theorems.hex_2b.hex_db.Thm_GroundTheory_Global_normHom_apply
import Theorems.hex_49.hex_7e.Thm_GroundTheory_Global_piRep_apply
import Theorems.hex_fa.hex_dc.Thm_GroundTheory_GroupCoh_restrictEnd_apply
import Theorems.hex_e0.hex_e2.Thm_GroundTheory_LocalField_Abstract_ClassFieldData_FrobeniusLift_coe_field
import Theorems.hex_0b.hex_a9.Thm_GroundTheory_LocalField_Abstract_ClassFieldData_FrobeniusLift_field_inf_ker
import Theorems.hex_92.hex_86.Thm_GroundTheory_LocalField_Abstract_ClassFieldData_FrobeniusLift_inertiaDegree_field
import Theorems.hex_17.hex_45.Thm_GroundTheory_LocalField_Abstract_ClassFieldData_reciprocity_mk_eq_norm
import Theorems.hex_9c.hex_73.Thm_GroundTheory_LocalField_Abstract_ClassFieldData_valuation_eq_iff
import Theorems.hex_61.hex_6a.Thm_GroundTheory_LocalField_Abstract_coe_norm_congr
import Theorems.hex_e1.hex_3d.Thm_GroundTheory_LocalField_Abstract_cosetConj_mk
import Theorems.hex_9d.hex_2d.Thm_GroundTheory_LocalField_Abstract_index_eq_mul
import Theorems.hex_4d.hex_96.Thm_GroundTheory_LocalField_Abstract_mem_fixedModule_frobeniusClosure
import Theorems.hex_79.hex_c8.Thm_GroundTheory_LocalField_FormalGroup_IdealPoint_val_neg
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map
import Theorems.hex_fc.hex_08.Thm_GroundTheory_LocalField_FormalGroup_Iso_ofIsUnit_hom
import Theorems.hex_21.hex_4a.Thm_GroundTheory_LocalField_FormalGroup_coeff_zero_ltEisenstein
import Theorems.hex_6f.hex_01.Thm_GroundTheory_LocalField_FormalGroup_isEisensteinAt_ltEisenstein
import Theorems.hex_42.hex_33.Thm_GroundTheory_LocalField_FormalGroup_ltEisenstein_monic
import Theorems.hex_83.hex_b3.Thm_GroundTheory_LocalField_StableFiltration_coe_smul_F
import Theorems.hex_d2.hex_83.Thm_GroundTheory_LocalField_coe_homeomorphOfIsAlgebraic
import Theorems.hex_cd.hex_13.Thm_GroundTheory_LocalField_coe_normUnits
import Theorems.hex_59.hex_17.Thm_GroundTheory_LocalField_coe_norm_top
import Theorems.hex_09.hex_a4.Thm_GroundTheory_LocalField_coe_smul_integerUnits
import Theorems.hex_60.hex_c6.Thm_GroundTheory_LocalField_exists_fixed_root_ltEisenstein
import Theorems.hex_21.hex_09.Thm_GroundTheory_LocalField_galoisEquivResidue_apply
import Theorems.hex_d9.hex_5d.Thm_GroundTheory_LocalField_integerToCompleted_apply
import Theorems.hex_39.hex_2f.Thm_GroundTheory_LocalField_irreducible_map_of_isEisensteinAt
import Theorems.hex_bc.hex_e9.Thm_GroundTheory_LocalField_isDiscreteModule_units
import Theorems.hex_2f.hex_0e.Thm_GroundTheory_LocalField_localClassFieldData_deg
import Theorems.hex_45.hex_73.Thm_GroundTheory_LocalField_localClassFieldData_val
import Theorems.hex_04.hex_b8.Thm_GroundTheory_LocalField_localClassFieldTheory_deg
import Theorems.hex_83.hex_4a.Thm_GroundTheory_LocalField_localClassFieldTheory_val
import Theorems.hex_59.hex_1c.Thm_GroundTheory_LocalField_localClassFieldTheory_val_apply
import Theorems.hex_fe.hex_f8.Thm_GroundTheory_LocalField_maximalUnramifiedExtensionGaloisEquiv_apply
import Theorems.hex_70.hex_f9.Thm_GroundTheory_LocalField_ord_zero
import Theorems.hex_32.hex_4f.Thm_GroundTheory_LocalField_residueAlgEquiv_residue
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
attribute [local simp] GroundTheory.LocalField.Abstract.cosetConj_mk
attribute [local simp] GroundTheory.LocalField.FormalGroup.Iso.ofIsUnit_hom
attribute [local simp] GroundTheory.LocalField.StableFiltration.coe_smul_F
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



set_option autoImplicit false
noncomputable section
open PowerSeries IsLocalRing ValuativeRel GroundTheory.LocalField.FormalGroup IntermediateField
open GroundTheory GroundTheory.LocalField
open Abstract
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {Ω : Type*} [Field Ω] [ValuativeRel Ω] [TopologicalSpace Ω] [IsValuativeTopology Ω]
  [Algebra K Ω] [ValuativeExtension K Ω] [IsSepClosure K Ω]
  {π : 𝒪[K]} (hπ : Irreducible π) {f : PowerSeries 𝒪[K]} (hf : IsLubinTateSeries π f)
attribute [local instance] isDiscreteModule_units
include hπ hf
set_option maxHeartbeats 1000000
namespace GroundTheory.LocalField
theorem _root_.solution (m : ℕ) (U : OpenSubgroup (Ω ≃ₐ[K] Ω))
    [((U : Subgroup (Ω ≃ₐ[K] Ω)).subgroupOf
      ((⊤ : OpenSubgroup (Ω ≃ₐ[K] Ω)) : Subgroup (Ω ≃ₐ[K] Ω))).Normal]
    (hUH : (U : Subgroup (Ω ≃ₐ[K] Ω)) ≤ (lubinTateField Ω hπ hf (m + 1)).fixingSubgroup)
    (hHU : (lubinTateField Ω hπ hf (m + 1)).fixingSubgroup ⊓ (unramifiedDegree K Ω).ker ≤ U)
    (w : 𝒪[K]ˣ) (σ : Ω ≃ₐ[K] Ω) (hσd : unramifiedDegree K Ω σ = Multiplicative.ofAdd 1)
    (hσ : ∀ x ∈ lubinTateTorsion Ω (hπ := hπ) hf (m + 1),
      lubinTateGalPointMap (hπ := hπ) hf σ x = ((w⁻¹ : 𝒪[K]ˣ) : 𝒪[K]) • x) :
    (localClassFieldTheory K Ω).reciprocity (le_top : U ≤ ⊤)
        (localClassFieldTheory K Ω).classFieldAxiom (QuotientGroup.mk ⟨σ, by simp⟩) =
      QuotientGroup.mk (baseUnitsEquiv.symm (unitUniformizerPow hπ w 1)) := by
  have : IsSepClosed Ω := IsSepClosure.sep_closed K

  have hinert : inertiaDegree (localClassFieldTheory K Ω).deg
      ((⊤ : OpenSubgroup (Ω ≃ₐ[K] Ω)) : Subgroup (Ω ≃ₐ[K] Ω)) = 1 := by
    rw [localClassFieldTheory_deg]
    exact inertiaDegree_unramifiedDegree_top
  let s : (localClassFieldTheory K Ω).FrobeniusLift ⊤ :=
    { elt := σ
      mem := by simp
      deg := 1
      deg_pos := one_pos
      deg_eq := by rw [hinert, localClassFieldTheory_deg, hσd]; simp }

  obtain ⟨l, hlE, hl⟩ := exists_lubinTateField_eq_adjoin_eisenstein (Ω := Ω) hπ hf m
  obtain ⟨x, hxP, hσx, hτx⟩ := exists_fixed_root_ltEisenstein hπ w m σ hσd hl
    (apply_root_eq_psEval hπ hf m w σ hσ hl)
  have hwπ : ((w : 𝒪[K]) * π : 𝒪[K]) ≠ 0 := mul_ne_zero w.ne_zero hπ.ne_zero
  have hx0 : x ≠ 0 := by
    rintro rfl
    rw [Polynomial.aeval_def, Polynomial.eval₂_at_zero, Polynomial.coeff_map,
      coeff_zero_ltEisenstein, map_eq_zero_iff _ (FaithfulSMul.algebraMap_injective K Ω),
      map_eq_zero_iff _ (FaithfulSMul.algebraMap_injective 𝒪[K] K)] at hxP
    exact hwπ hxP

  have hy : (-(Units.mk0 x hx0) : Ωˣ) ∈
      fixedModule Ωˣ ((s.field U le_top : OpenSubgroup (Ω ≃ₐ[K] Ω)) : Subgroup (Ω ≃ₐ[K] Ω)) := by
    rw [ClassFieldData.FrobeniusLift.coe_field]
    refine mem_fixedModule_frobeniusClosure.mpr ⟨?_, ?_⟩
    · rw [mem_fixedModule_units_iff']
      intro g hg
      obtain ⟨hgU, hgk⟩ := Subgroup.mem_inf.mp hg
      have hgker : g ∈ (maximalUnramifiedExtension K Ω).fixingSubgroup := by
        rw [← ker_unramifiedDegree]
        exact hgk
      have hgl : g l = l := (mem_fixingSubgroup_iff _ g).mp (hUH hgU) l
        (hlE ▸ mem_adjoin_simple_self K l)
      have hgx := hτx g (fun y hy => (mem_fixingSubgroup_iff _ g).mp hgker y hy) hgl
      rw [Units.val_neg, Units.val_mk0, map_neg, hgx]
    · apply Units.ext
      change σ ((-(Units.mk0 x hx0) : Ωˣ) : Ω) = ((-(Units.mk0 x hx0) : Ωˣ) : Ω)
      rw [Units.val_neg, Units.val_mk0, map_neg, hσx]

  set S := s.field U le_top with hS
  have hFfix : (fixedField ((S : OpenSubgroup (Ω ≃ₐ[K] Ω)) : Subgroup (Ω ≃ₐ[K] Ω))).fixingSubgroup =
      (S : Subgroup (Ω ≃ₐ[K] Ω)) :=
    fixingSubgroup_fixedField_openSubgroup S
  have hxF : x ∈ fixedField ((S : OpenSubgroup (Ω ≃ₐ[K] Ω)) : Subgroup (Ω ≃ₐ[K] Ω)) := by
    rw [mem_fixedField_iff]
    intro g hg
    have h1 := (mem_fixedModule_units_iff' _ _).mp hy g hg
    rw [Units.val_neg, Units.val_mk0, map_neg, neg_inj] at h1
    exact h1
  have hπ' : Irreducible ((w : 𝒪[K]) * π) := (irreducible_units_mul w).2 hπ
  have hq := one_lt_card_residueField' K
  have hdeg : 0 < (ltEisenstein ((w : 𝒪[K]) * π) m).natDegree := by
    rw [(ltEisenstein_monic _ m).2]
    exact Nat.mul_pos (by omega) (pow_pos (by omega) m)
  have hmon := (ltEisenstein_monic ((w : 𝒪[K]) * π) m).1
  have hint : IsIntegral K x := ⟨_, hmon.map _, hxP⟩
  have hmin : minpoly K x = (ltEisenstein ((w : 𝒪[K]) * π) m).map (algebraMap 𝒪[K] K) :=
    (minpoly.eq_of_irreducible_of_monic
      (irreducible_map_of_isEisensteinAt (isEisensteinAt_ltEisenstein hπ' m) hdeg) hxP
      (hmon.map _)).symm
  have hindex : (S : Subgroup (Ω ≃ₐ[K] Ω)).index = (ltEisenstein ((w : 𝒪[K]) * π) m).natDegree := by
    have hinf : (U : Subgroup (Ω ≃ₐ[K] Ω)) ⊓ (unramifiedDegree K Ω).ker =
        (lubinTateField Ω hπ hf (m + 1)).fixingSubgroup ⊓ (unramifiedDegree K Ω).ker :=
      le_antisymm (inf_le_inf_right _ hUH) (le_inf hHU inf_le_right)
    have hSk := ClassFieldData.FrobeniusLift.field_inf_ker le_top s (L := U)
    rw [localClassFieldTheory_deg] at hSk
    rw [index_eq_mul (localClassFieldTheory K Ω).surjective_deg,
      ClassFieldData.FrobeniusLift.inertiaDegree_field, hinert, mul_one, mul_one,
      Abstract.ramificationIndex, localClassFieldTheory_deg, ← Subgroup.inf_relIndex_right, hSk, hinf,
      Subgroup.inf_relIndex_right, ← Abstract.ramificationIndex,
      ramificationIndex_fixingSubgroup_lubinTateField hπ hf (Nat.succ_pos m),
      finrank_lubinTateField hπ hf (Nat.succ_pos m), (ltEisenstein_monic _ m).2, Nat.succ_sub_one]
  have hFeq : K⟮x⟯ = fixedField ((S : OpenSubgroup (Ω ≃ₐ[K] Ω)) : Subgroup (Ω ≃ₐ[K] Ω)) := by
    refine eq_of_le_of_finrank_eq (adjoin_simple_le_iff.mpr hxF) ?_
    rw [adjoin.finrank hint, hmin, Polynomial.natDegree_map_eq_of_injective
      (FaithfulSMul.algebraMap_injective 𝒪[K] K), finrank_eq_fixingSubgroup_index, hFfix, hindex]

  have hnegxF : -x ∈ fixedField ((S : OpenSubgroup (Ω ≃ₐ[K] Ω)) : Subgroup (Ω ≃ₐ[K] Ω)) :=
    neg_mem hxF
  have hnormF : Algebra.norm K
      (⟨-x, hnegxF⟩ : fixedField ((S : OpenSubgroup (Ω ≃ₐ[K] Ω)) : Subgroup (Ω ≃ₐ[K] Ω))) =
      (((w : 𝒪[K]) * π : 𝒪[K]) : K) := by
    have he : IntermediateField.equivOfEq hFeq (-AdjoinSimple.gen K x) = ⟨-x, hnegxF⟩ :=
      Subtype.ext (by simp)
    rw [← he, Algebra.norm_eq_of_algEquiv, norm_neg_gen_eq_coeff_zero hint, hmin,
      Polynomial.coeff_map, coeff_zero_ltEisenstein]
    rfl
  have hfi : ((fixedField ((S : OpenSubgroup (Ω ≃ₐ[K] Ω)) :
      Subgroup (Ω ≃ₐ[K] Ω))).fixingSubgroup.subgroupOf ⊤).FiniteIndex := by
    rw [hFfix]
    infer_instance
  let a : fixedModule Ωˣ ((S : OpenSubgroup (Ω ≃ₐ[K] Ω)) : Subgroup (Ω ≃ₐ[K] Ω)) :=
    ⟨-(Units.mk0 x hx0), hy⟩
  have hnorm : baseUnitsEquiv (norm Ωˣ (⊤ : Subgroup (Ω ≃ₐ[K] Ω))
      ((S : OpenSubgroup (Ω ≃ₐ[K] Ω)) : Subgroup (Ω ≃ₐ[K] Ω)) a) = unitUniformizerPow hπ w 1 := by
    apply Units.ext
    apply (algebraMap K Ω).injective
    rw [algebraMap_baseUnitsEquiv, coe_norm_congr rfl hFfix.symm, coe_norm_top,
      coe_unitUniformizerPow_one, ← hnormF]
    congr 2

  have hval : (localClassFieldTheory K Ω).valuation S a = Multiplicative.ofAdd 1 := by
    rw [ClassFieldData.valuation_eq_iff, ClassFieldData.FrobeniusLift.inertiaDegree_field, hinert]
    apply Multiplicative.toAdd.injective
    rw [localClassFieldTheory_val_apply, hnorm, ord_unitUniformizerPow_one]
    simp [s]
  have key := (localClassFieldTheory K Ω).reciprocity_mk_eq_norm (le_top : U ≤ ⊤)
    (localClassFieldTheory K Ω).classFieldAxiom s hval
  refine key.trans ?_
  congr 1
  apply baseUnitsEquiv.injective
  rw [MulEquiv.apply_symm_apply]
  exact hnorm
end GroundTheory.LocalField
