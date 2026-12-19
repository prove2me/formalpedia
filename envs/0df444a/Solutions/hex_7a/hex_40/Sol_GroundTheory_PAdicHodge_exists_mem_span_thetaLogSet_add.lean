-- Prove2me | solution 1 for GroundTheory.PAdicHodge.exists_mem_span_thetaLogSet_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-19T00:55:16.214242+00:00
-- url     : https://prove2.me/submissions/d8dd0f1a-aa28-4b36-933a-680538431fc3

import Mathlib
import Definitions.hex_2d.hex_07.Def_GroundTheory_PAdicHodge_WAKummerLog
import Definitions.hex_ed.hex_e4.Def_GroundTheory_PAdicHodge_BCrisRegularFinal
import Definitions.hex_0f.hex_84.Def_GroundTheory_PAdicHodge_BdRInvariants
import Definitions.hex_66.hex_0c.Def_GroundTheory_PAdicHodge_AxLemma
import Definitions.hex_1b.hex_e5.Def_GroundTheory_PAdicHodge_FundamentalSeqSurj
import Definitions.hex_5c.hex_44.Def_GroundTheory_PAdicHodge_ExistsNormLeOfNormLtOneFinite
import Theorems.hex_13.hex_1e.Thm_GroundTheory_PAdicHodge_gal_smul_theta_logTeich
import Theorems.hex_07.hex_43.Thm_GroundTheory_PAdicHodge_norm_natCast_padicAlgCl_lt_one
import Theorems.hex_cb.hex_06.Thm_GroundTheory_PAdicHodge_coe_padicAlgCl_eq
import Theorems.hex_10.hex_a7.Thm_GroundTheory_Global_cycSub_apply
import Theorems.hex_2b.hex_db.Thm_GroundTheory_Global_normHom_apply
import Theorems.hex_49.hex_7e.Thm_GroundTheory_Global_piRep_apply
import Theorems.hex_fa.hex_dc.Thm_GroundTheory_GroupCoh_restrictEnd_apply
import Theorems.hex_8c.hex_8a.Thm_GroundTheory_LocalField_Abstract_coe_conjHom
import Theorems.hex_e1.hex_3d.Thm_GroundTheory_LocalField_Abstract_cosetConj_mk
import Theorems.hex_52.hex_33.Thm_GroundTheory_LocalField_Abstract_limitConj_mk
import Theorems.hex_fc.hex_08.Thm_GroundTheory_LocalField_FormalGroup_Iso_ofIsUnit_hom
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans
import Theorems.hex_83.hex_b3.Thm_GroundTheory_LocalField_StableFiltration_coe_smul_F
import Theorems.hex_e5.hex_3a.Thm_GroundTheory_LocalField_WeilGroup_coe_inertiaEquiv_apply
import Theorems.hex_49.hex_a4.Thm_GroundTheory_LocalField_WeilGroup_ext
import Theorems.hex_91.hex_9d.Thm_GroundTheory_LocalField_WeilGroup_toGal_mk
import Theorems.hex_25.hex_45.Thm_GroundTheory_LocalField_abelianRestrict_mk
import Theorems.hex_b2.hex_95.Thm_GroundTheory_LocalField_coe_conjUnits
import Theorems.hex_d2.hex_83.Thm_GroundTheory_LocalField_coe_homeomorphOfIsAlgebraic
import Theorems.hex_54.hex_36.Thm_GroundTheory_LocalField_coe_integerAlgEquivOfAlgEquiv_apply
import Theorems.hex_cd.hex_13.Thm_GroundTheory_LocalField_coe_normUnits
import Theorems.hex_09.hex_a4.Thm_GroundTheory_LocalField_coe_smul_integerUnits
import Theorems.hex_21.hex_09.Thm_GroundTheory_LocalField_galoisEquivResidue_apply
import Theorems.hex_6e.hex_c4.Thm_GroundTheory_LocalField_herbrandPhiOrderIso_apply
import Theorems.hex_d7.hex_10.Thm_GroundTheory_LocalField_herbrandPhi_herbrandPsi
import Theorems.hex_a8.hex_04.Thm_GroundTheory_LocalField_herbrandPsi_herbrandPhi
import Theorems.hex_9c.hex_68.Thm_GroundTheory_LocalField_herbrandPsi_zero
import Theorems.hex_d9.hex_5d.Thm_GroundTheory_LocalField_integerToCompleted_apply
import Theorems.hex_2f.hex_0e.Thm_GroundTheory_LocalField_localClassFieldData_deg
import Theorems.hex_45.hex_73.Thm_GroundTheory_LocalField_localClassFieldData_val
import Theorems.hex_04.hex_b8.Thm_GroundTheory_LocalField_localClassFieldTheory_deg
import Theorems.hex_83.hex_4a.Thm_GroundTheory_LocalField_localClassFieldTheory_val
import Theorems.hex_41.hex_1c.Thm_GroundTheory_LocalField_lowerIndex_inv
import Theorems.hex_fe.hex_dd.Thm_GroundTheory_LocalField_lowerIndex_one
import Theorems.hex_cf.hex_63.Thm_GroundTheory_LocalField_lowerIndex_restrictScalars
import Theorems.hex_fe.hex_f8.Thm_GroundTheory_LocalField_maximalUnramifiedExtensionGaloisEquiv_apply
import Theorems.hex_70.hex_f9.Thm_GroundTheory_LocalField_ord_zero
import Theorems.hex_40.hex_4f.Thm_GroundTheory_LocalField_ramificationQuotientToUnits_mk
import Theorems.hex_32.hex_4f.Thm_GroundTheory_LocalField_residueAlgEquiv_residue
import Theorems.hex_86.hex_6a.Thm_GroundTheory_LocalField_rootEval_C
import Theorems.hex_82.hex_ae.Thm_GroundTheory_LocalField_rootEval_X
import Theorems.hex_18.hex_0b.Thm_GroundTheory_LocalField_unitsEquivResidueProd_fst
import Theorems.hex_35.hex_67.Thm_GroundTheory_LocalField_unitsEquivResidueProd_symm_apply
import Theorems.hex_54.hex_03.Thm_GroundTheory_LocalField_upperRamificationGroup_herbrandPhi
import Theorems.hex_d8.hex_72.Thm_GroundTheory_LocalField_upperRamificationGroup_zero
import Theorems.hex_e0.hex_fa.Thm_GroundTheory_PAdicHodge_ACris_exists_untilt_eq_of_cp
import Theorems.hex_eb.hex_7f.Thm_GroundTheory_PAdicHodge_ACris_theta_logTeich_sub_mem
import Theorems.hex_52.hex_80.Thm_GroundTheory_PAdicHodge_IntermediateField_norm_coe
import Theorems.hex_be.hex_bf.Thm_GroundTheory_PAdicHodge_IsPerfectoidField_untilt_zero
import Theorems.hex_fe.hex_e8.Thm_GroundTheory_PAdicHodge_IsRegular_coe_basisOfIsAdmissible
import Theorems.hex_8f.hex_b8.Thm_GroundTheory_PAdicHodge_NormTower_Fam_one_val
import Theorems.hex_93.hex_69.Thm_GroundTheory_PAdicHodge_NormTower_Fam_zero_val
import Theorems.hex_7e.hex_26.Thm_GroundTheory_PAdicHodge_NormTower_N_one
import Theorems.hex_4e.hex_a8.Thm_GroundTheory_PAdicHodge_NormTower_N_zero
import Theorems.hex_f1.hex_68.Thm_GroundTheory_PAdicHodge_TeichLift_coeff_ofCoeff
import Theorems.hex_cc.hex_81.Thm_GroundTheory_PAdicHodge_TeichLift_coeff_zero_elem
import Theorems.hex_b9.hex_be.Thm_GroundTheory_PAdicHodge_coe_toInvariantRing
import Theorems.hex_99.hex_7a.Thm_GroundTheory_PAdicHodge_exists_eq_coe_of_forall_smul_eq
import Theorems.hex_89.hex_1b.Thm_GroundTheory_PAdicHodge_gal_smul_coe_of_mem
import Theorems.hex_42.hex_12.Thm_GroundTheory_PAdicHodge_normTrace_zero
import Theorems.hex_8c.hex_ba.Thm_GroundTheory_PAdicHodge_nrm_eq_zero
import Theorems.hex_3e.hex_d6.Thm_GroundTheory_PAdicHodge_nrm_neg
import Theorems.hex_37.hex_38.Thm_GroundTheory_PAdicHodge_nrm_one
import Theorems.hex_7c.hex_36.Thm_GroundTheory_PAdicHodge_nrm_zero
import Theorems.hex_74.hex_4e.Thm_GroundTheory_PAdicHodge_seriesEval_X
import Theorems.hex_9d.hex_7b.Thm_GroundTheory_PAdicHodge_tiltMap_algebraMap
import Theorems.hex_8a.hex_9e.Thm_P2M_GroundTheory_PAdicHodge_TeichLift_coeff___mul_zero_c24e500c7aa0
import Theorems.hex_b4.hex_89.Thm_P2M_GroundTheory_PAdicHodge_WittTilt_teichLift___5f5b1ec71a65
import Theorems.hex_3a.hex_ed.Thm_P2M_GroundTheory_PAdicHodge_normTraceF__apply_b99e2e848285
import Theorems.hex_ad.hex_46.Thm_P2M_GroundTheory_PAdicHodge_normTrace__apply_81a03c79b867
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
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
attribute [local simp] GroundTheory.LocalField.WeilGroup.coe_inertiaEquiv_apply
attribute [local simp] GroundTheory.LocalField.WeilGroup.toGal_mk
attribute [local simp] GroundTheory.LocalField.abelianRestrict_mk
attribute [local simp] GroundTheory.LocalField.coe_conjUnits
attribute [local simp] GroundTheory.LocalField.coe_homeomorphOfIsAlgebraic
attribute [local simp] GroundTheory.LocalField.coe_integerAlgEquivOfAlgEquiv_apply
attribute [local simp] GroundTheory.LocalField.coe_normUnits
attribute [local simp] GroundTheory.LocalField.coe_smul_integerUnits
attribute [local simp] GroundTheory.LocalField.galoisEquivResidue_apply
attribute [local simp] GroundTheory.LocalField.herbrandPhiOrderIso_apply
attribute [local simp] GroundTheory.LocalField.herbrandPhi_herbrandPsi
attribute [local simp] GroundTheory.LocalField.herbrandPsi_herbrandPhi
attribute [local simp] GroundTheory.LocalField.herbrandPsi_zero
attribute [local simp] GroundTheory.LocalField.integerToCompleted_apply
attribute [local simp] GroundTheory.LocalField.localClassFieldData_deg
attribute [local simp] GroundTheory.LocalField.localClassFieldData_val
attribute [local simp] GroundTheory.LocalField.localClassFieldTheory_deg
attribute [local simp] GroundTheory.LocalField.localClassFieldTheory_val
attribute [local simp] GroundTheory.LocalField.lowerIndex_inv
attribute [local simp] GroundTheory.LocalField.lowerIndex_one
attribute [local simp] GroundTheory.LocalField.lowerIndex_restrictScalars
attribute [local simp] GroundTheory.LocalField.maximalUnramifiedExtensionGaloisEquiv_apply
attribute [local simp] GroundTheory.LocalField.ord_zero
attribute [local simp] GroundTheory.LocalField.ramificationQuotientToUnits_mk
attribute [local simp] GroundTheory.LocalField.residueAlgEquiv_residue
attribute [local simp] GroundTheory.LocalField.rootEval_C
attribute [local simp] GroundTheory.LocalField.rootEval_X
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_fst
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_symm_apply
attribute [local simp] GroundTheory.LocalField.upperRamificationGroup_herbrandPhi
attribute [local simp] GroundTheory.LocalField.upperRamificationGroup_zero
attribute [local simp] GroundTheory.PAdicHodge.IsRegular.coe_basisOfIsAdmissible
attribute [local simp] GroundTheory.PAdicHodge.NormTower.Fam.one_val
attribute [local simp] GroundTheory.PAdicHodge.NormTower.Fam.zero_val
attribute [local simp] GroundTheory.PAdicHodge.NormTower.N_one
attribute [local simp] GroundTheory.PAdicHodge.NormTower.N_zero
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.coeff_ofCoeff
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.coeff_zero_elem
attribute [local simp] GroundTheory.PAdicHodge.coe_toInvariantRing
attribute [local simp] GroundTheory.PAdicHodge.normTrace_zero
attribute [local simp] GroundTheory.PAdicHodge.nrm_eq_zero
attribute [local simp] GroundTheory.PAdicHodge.nrm_neg
attribute [local simp] GroundTheory.PAdicHodge.nrm_one
attribute [local simp] GroundTheory.PAdicHodge.nrm_zero
attribute [local simp] GroundTheory.PAdicHodge.seriesEval_X
attribute [local simp] GroundTheory.PAdicHodge.tiltMap_algebraMap
attribute [local simp] P2M_GroundTheory_PAdicHodge_TeichLift_coeff___mul_zero_c24e500c7aa0
attribute [local simp] P2M_GroundTheory_PAdicHodge_WittTilt_teichLift___5f5b1ec71a65
attribute [local simp] P2M_GroundTheory_PAdicHodge_normTraceF__apply_b99e2e848285
attribute [local simp] P2M_GroundTheory_PAdicHodge_normTrace__apply_81a03c79b867



set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open _root_.WittVector IsLocalRing
open GroundTheory GroundTheory.PAdicHodge
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝒪" => normInteger ℂ_[p]
local notation "𝒪♭" => PreTilt (normInteger ℂ_[p]) p
variable (K : IntermediateField ℚ_[p] (PadicAlgCl p))
variable {K}
namespace GroundTheory.PAdicHodge
theorem _root_.solution [FiniteDimensional ℚ_[p] K] {β : PadicAlgCl p} (hβ : β ∈ K)
    (hβ1 : ‖β‖ ≤ 1) : ∃ v ∈ Submodule.span ℚ_[p] (thetaLogSet K), ∃ β' ∈ K, ‖β'‖ ≤ 1 ∧
      β = v + (p : PadicAlgCl p) * β' := by
  set P : PadicAlgCl p := (p : PadicAlgCl p) with hP
  have hP0 : P ≠ 0 := by rw [hP]; exact_mod_cast hp.out.ne_zero
  have hP1 : ‖P‖ < 1 := norm_natCast_padicAlgCl_lt_one
  have hPK : P ∈ K := natCast_mem K p
  set y₀ : PadicAlgCl p := 1 + P ^ 2 * β with hy₀
  have hy₀K : y₀ ∈ K := add_mem (one_mem K) (mul_mem (pow_mem hPK 2) hβ)
  have hy₀1 : ‖y₀‖ ≤ 1 := by
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (by simp) ?_)
    rw [norm_mul, norm_pow]
    exact mul_le_one₀ (pow_le_one₀ (norm_nonneg _) hP1.le) (norm_nonneg _) hβ1
  set X : 𝒪 := ⟨((y₀ : PadicAlgCl p) : ℂ_[p]), mem_normInteger.2 (by
    rw [UniformSpace.Completion.norm_coe]; exact hy₀1)⟩ with hX
  set c : 𝒪 := ⟨((β : PadicAlgCl p) : ℂ_[p]), mem_normInteger.2 (by
    rw [UniformSpace.Completion.norm_coe]; exact hβ1)⟩ with hc
  obtain ⟨x, hxX⟩ := ACris.exists_untilt_eq_of_cp X
  have hxc : PreTilt.untilt x - 1 = (p : 𝒪) ^ 2 * c := by
    rw [hxX]
    apply Subtype.ext
    simp only [hX, hc, hy₀, hP, AddSubgroupClass.coe_sub, OneMemClass.coe_one, MulMemClass.coe_mul,
      SubmonoidClass.coe_pow, SubringClass.coe_natCast, coe_padicAlgCl_eq, map_add, map_one, map_mul,
      map_pow, map_natCast]
    ring
  have hx : PreTilt.untilt x - 1 ∈ Ideal.span {(p : 𝒪)} := by
    rw [hxc, pow_two, mul_assoc]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
  have hx0 : x ≠ 0 := by
    intro h
    have h1 : ((PreTilt.untilt x : 𝒪) : ℂ_[p]) = 0 := by
      rw [h, IsPerfectoidField.untilt_zero]; rfl
    rw [hxX, hX] at h1
    have h2 : y₀ = 0 := UniformSpace.Completion.coe_injective _ (by simpa using h1)
    have h3 : ‖P ^ 2 * β‖ < 1 := by
      rw [norm_mul, norm_pow]
      calc ‖P‖ ^ 2 * ‖β‖ ≤ ‖P‖ ^ 2 * 1 := by gcongr
        _ < 1 := by rw [mul_one]; exact pow_lt_one₀ (norm_nonneg _) hP1 two_ne_zero
    have h4 : P ^ 2 * β = -1 := by rw [hy₀] at h2; linear_combination h2
    rw [h4, norm_neg, norm_one] at h3
    exact lt_irrefl _ h3
  have hfix : ∀ σ : Gal(PadicAlgCl p/K),
      σ • ((PreTilt.untilt x : 𝒪) : ℂ_[p]) = ((PreTilt.untilt x : 𝒪) : ℂ_[p]) := fun σ => by
    rw [hxX, hX]
    exact gal_smul_coe_of_mem σ ⟨y₀, hy₀K⟩
  obtain ⟨sK, hsK⟩ := exists_eq_coe_of_forall_smul_eq (gal_smul_theta_logTeich hx0 hfix hx)
  have hsS : (sK : PadicAlgCl p) ∈ thetaLogSet K := ⟨sK.2, x, hx, hx0, hfix, hsK.symm⟩
  have hr := ACris.theta_logTeich_sub_mem hx hxc
  rw [mem_span_singleton_iff_norm_le] at hr
  have hr' : ‖(sK : PadicAlgCl p) - P ^ 2 * β‖ ≤ ‖P‖ ^ 3 := by
    rw [← UniformSpace.Completion.norm_coe]
    have e : ((((sK : PadicAlgCl p) - P ^ 2 * β : PadicAlgCl p)) : ℂ_[p]) =
        (((ACris.theta ℂ_[p] p (ACris.logTeich hx) - (p : 𝒪) ^ 2 * c : 𝒪)) : ℂ_[p]) := by
      rw [AddSubgroupClass.coe_sub, ← hsK]
      simp only [hc, hP, MulMemClass.coe_mul, SubmonoidClass.coe_pow, SubringClass.coe_natCast,
        coe_padicAlgCl_eq, map_sub, map_mul, map_pow, map_natCast]
    rw [e]
    refine hr.trans (le_of_eq ?_)
    rw [show (((p : 𝒪) ^ 3 : 𝒪) : ℂ_[p]) = ((P ^ 3 : PadicAlgCl p) : ℂ_[p]) by
      simp [hP, coe_padicAlgCl_eq], UniformSpace.Completion.norm_coe, norm_pow]
  refine ⟨((p : ℚ_[p]) ^ 2)⁻¹ • (sK : PadicAlgCl p),
    Submodule.smul_mem _ _ (Submodule.subset_span hsS),
    -(P ^ 3)⁻¹ * ((sK : PadicAlgCl p) - P ^ 2 * β), ?_, ?_, ?_⟩
  · exact mul_mem (neg_mem (inv_mem (pow_mem hPK 3))) (sub_mem sK.2 (mul_mem (pow_mem hPK 2) hβ))
  · rw [norm_mul, norm_neg, norm_inv, norm_pow]
    rw [inv_mul_le_iff₀ (pow_pos (norm_pos_iff.2 hP0) 3), mul_one]
    exact hr'
  · rw [Algebra.smul_def, map_inv₀, map_pow, map_natCast, ← hP]
    field_simp
    ring
end GroundTheory.PAdicHodge
