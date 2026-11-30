-- Prove2me | solution 1 for GlobalTheory.LocLanglands.SphFac.fixed_KO_of_isSubquotient
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T09:29:23.699033+00:00
-- url     : https://prove2.me/submissions/bf12eba9-9c49-42bc-a1de-be35f1b2aa33

import Mathlib
import Definitions.hex_ff.hex_16.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_Langlands
import Definitions.hex_15.hex_a7.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__LocalLanglandsExists_8b8d22b5931339c7
import Definitions.hex_bd.hex_2c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__DepthZeroCuspidalLL_1bce63c678141676
import Definitions.hex_dc.hex_94.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__LocalConverseGL_414189254d607d2a
import Definitions.hex_8b.hex_b1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__LanglandsExhaustionGL_80d5d41743c10de7
import Definitions.hex_37.hex_14.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__DepthZeroInduction_aa5ea5fdca2dd31e
import Definitions.hex_72.hex_8a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BrauerDegreeZero_fefd58e19a2fa426
import Definitions.hex_84.hex_bd.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__LanglandsMultisegments_3817ea712472a9cc
import Definitions.hex_bb.hex_07.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StandardCosocleGL_b40d423be58a90da
import Definitions.hex_d3.hex_63.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsCellOfIsSubquotient
import Definitions.hex_c0.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HasFiniteLengthOfIsIrreducible
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_71.hex_bd.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ChevalleyUnits_44a913e24a17d21a
import Definitions.hex_30.hex_66.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsContractNeZero
import Definitions.hex_98.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsSphericalFactorOfSphericalSubquotient
import Theorems.hex_f7.hex_00.Thm_GlobalTheory_LocLanglands_SphFac_exists_fixed_of_parInd_KO
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_e2.hex_c2.Thm_GlobalTheory_CuspRep_lie_apply
import Theorems.hex_b6.hex_9e.Thm_GlobalTheory_FiniteGL_genericLine_apply
import Theorems.hex_ac.hex_dd.Thm_GlobalTheory_FiniteGL_mirabInduced_apply
import Theorems.hex_c5.hex_16.Thm_GlobalTheory_FiniteGL_restrictMirab_apply
import Theorems.hex_29.hex_89.Thm_GlobalTheory_LGrp_checkFun_apply
import Theorems.hex_c8.hex_ac.Thm_GlobalTheory_LGrp_checkFun_checkFun
import Theorems.hex_d1.hex_ea.Thm_GlobalTheory_LGrp_lFactor_singleton
import Theorems.hex_66.hex_1f.Thm_GlobalTheory_LGrp_lFactor_zero
import Theorems.hex_37.hex_81.Thm_GlobalTheory_LocGL_HasSupport_isSmooth
import Theorems.hex_dd.hex_18.Thm_GlobalTheory_LocGL_idem_eq_zero_iff
import Theorems.hex_38.hex_0e.Thm_GlobalTheory_LocGL_idem_mem
import Theorems.hex_7b.hex_57.Thm_GlobalTheory_LocGL_idem_of_mem
import Theorems.hex_c1.hex_36.Thm_GlobalTheory_LocGL_msupp_add
import Theorems.hex_26.hex_bd.Thm_GlobalTheory_LocGL_msupp_singleton
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_c6.hex_4c.Thm_GlobalTheory_MultilinearContraction_contractMultilinear_apply
import Theorems.hex_9b.hex_66.Thm_GlobalTheory_MultilinearContraction_contract_tprod
import Theorems.hex_bd.hex_62.Thm_GlobalTheory_MultilinearContraction_prodForm_tprod
import Theorems.hex_3a.hex_a6.Thm_GlobalTheory_MultilinearContraction_prodMultilinear_apply
import Theorems.hex_d3.hex_fd.Thm_GlobalTheory_SmGL_IsSubquotient_isSmooth
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_d4.hex_88.Thm_GlobalTheory_SmGL_isSmooth_parInd
import Theorems.hex_7a.hex_7e.Thm_GlobalTheory_StepData_IntM_add
import Theorems.hex_a2.hex_e0.Thm_GlobalTheory_StepData_MaxM_add
import Theorems.hex_e8.hex_aa.Thm_GlobalTheory_WeilDeligne_WD_lpChar_mk
import Theorems.hex_39.hex_25.Thm_GlobalTheory_WeilDeligne_WD_lpDim_lpSp
import Theorems.hex_4c.hex_20.Thm_GlobalTheory_WeilDeligne_WD_lpDim_mk
import Theorems.hex_3c.hex_d9.Thm_GlobalTheory_WeilDeligne_WD_lpDual_mk
import Theorems.hex_e5.hex_23.Thm_GlobalTheory_WeilDeligne_WD_lpSum_mk
import Theorems.hex_4e.hex_e9.Thm_GlobalTheory_WeilDeligne_WD_unr_mk
import Theorems.hex_d3.hex_52.Thm_GlobalTheory_WeilDeligne_coe_qPow
import Theorems.hex_35.hex_23.Thm_GlobalTheory_WeilDeligne_deg_ineIncl
import Theorems.hex_d8.hex_27.Thm_GlobalTheory_WeilDeligne_qPow_zero
import Theorems.hex_c7.hex_c3.Thm_GlobalTheory_WeilDeligne_unrChar_apply
import Theorems.hex_4a.hex_de.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
import Theorems.hex_23.hex_10.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
import Theorems.hex_5e.hex_7e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
import Theorems.hex_cd.hex_a5.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
import Theorems.hex_b6.hex_ed.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
import Theorems.hex_69.hex_0e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
import Theorems.hex_71.hex_6c.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
import Theorems.hex_b7.hex_d0.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
import Theorems.hex_e9.hex_ef.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
import Theorems.hex_3c.hex_4d.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
import Theorems.hex_a7.hex_79.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
import Theorems.hex_7a.hex_89.Thm_P2M_GlobalTheory_SplitRead_Irr_ofDet___0c1eeb7f7a5b
import Theorems.hex_ee.hex_6b.Thm_P2M_GlobalTheory_SplitRead_Irr_ofIrrRep___6e3dac120fd0
import Theorems.hex_21.hex_6f.Thm_P2M_GlobalTheory_SplitRead_Irr_toIrrRep___68d42d7a13c4
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
import Theorems.hex_a1.hex_9b.Thm_Reformulated_TransposeInverseTheory_coe_transposeInv
import Theorems.hex_69.hex_6f.Thm_Reformulated_TransposeInverseTheory_transposeInv_symm
import Theorems.hex_3a.hex_fb.Thm_Reformulated_TransposeInverseTheory_transposeInv_transposeInv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.Frame.iso_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.CuspRep.lie_apply
attribute [local simp] GlobalTheory.FiniteGL.genericLine_apply
attribute [local simp] GlobalTheory.FiniteGL.mirabInduced_apply
attribute [local simp] GlobalTheory.FiniteGL.restrictMirab_apply
attribute [local simp] GlobalTheory.LGrp.checkFun_apply
attribute [local simp] GlobalTheory.LGrp.checkFun_checkFun
attribute [local simp] GlobalTheory.LGrp.lFactor_singleton
attribute [local simp] GlobalTheory.LGrp.lFactor_zero
attribute [local simp] GlobalTheory.LocGL.msupp_add
attribute [local simp] GlobalTheory.LocGL.msupp_singleton
attribute [local simp] GlobalTheory.MultilinearContraction.contractMultilinear_apply
attribute [local simp] GlobalTheory.MultilinearContraction.contract_tprod
attribute [local simp] GlobalTheory.MultilinearContraction.prodForm_tprod
attribute [local simp] GlobalTheory.MultilinearContraction.prodMultilinear_apply
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpChar_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpDim_lpSp
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpDim_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpDual_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpSum_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.unr_mk
attribute [local simp] GlobalTheory.WeilDeligne.coe_qPow
attribute [local simp] GlobalTheory.WeilDeligne.deg_ineIncl
attribute [local simp] GlobalTheory.WeilDeligne.qPow_zero
attribute [local simp] GlobalTheory.WeilDeligne.unrChar_apply
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
attribute [local simp] P2M_GlobalTheory_SplitRead_Irr_ofDet___0c1eeb7f7a5b
attribute [local simp] P2M_GlobalTheory_SplitRead_Irr_ofIrrRep___6e3dac120fd0
attribute [local simp] P2M_GlobalTheory_SplitRead_Irr_toIrrRep___68d42d7a13c4
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus
attribute [local simp] Reformulated.TransposeInverseTheory.coe_transposeInv
attribute [local simp] Reformulated.TransposeInverseTheory.transposeInv_symm
attribute [local simp] Reformulated.TransposeInverseTheory.transposeInv_transposeInv


section
open NumberField IsDedekindDomain ValuativeRel Matrix Polynomial Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.WeilDeligne GlobalTheory.LocLanglands GlobalTheory.Published
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
namespace GlobalTheory.LocLanglands.SphFac
open GlobalTheory.SplitRead GlobalTheory.StepData GlobalTheory.SmGL.DepthZero
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {n : Type} [Fintype n] [DecidableEq n]
  {α : Type} {m : α → Type} [Fintype α] [LinearOrder α] [∀ a, Fintype (m a)] [∀ a, DecidableEq (m a)]
private theorem exists_fixed_ne_zero_of_piTensor_fixed {Γ X : α → Type} [∀ a, Group (Γ a)] [∀ a, AddCommGroup (X a)]
    [∀ a, Module ℂ (X a)] (ρ : ∀ a, Representation ℂ (Γ a) (X a)) (K : ∀ a, Subgroup (Γ a))
    {w : PiTensorProduct ℂ X} (hw0 : w ≠ 0) (hw : ∀ g : ∀ a, Γ a, (∀ a, g a ∈ K a) → piTensor ρ g w = w)
    (a : α) : ∃ v ∈ fixed (ρ a) (K a), v ≠ 0 := by
  let B : ∀ b, Module.Basis _ ℂ (X b) := fun b => Module.Basis.ofVectorSpace ℂ (X b)
  let Bt := Basis.piTensorProduct B
  obtain ⟨t, ht⟩ : ∃ t, Bt.repr w t ≠ 0 := by
    by_contra hcon
    apply hw0
    have : Bt.repr w = 0 := Finsupp.ext fun t => by
      by_contra h
      exact hcon ⟨t, h⟩
    simpa using congrArg Bt.repr.symm this
  let S : Finset α := Finset.univ.erase a
  have hSne : ∀ b ∈ S, b ≠ a := fun b hb => Finset.ne_of_mem_erase hb
  have hSmem : ∀ b, b ≠ a → b ∈ S := fun b hb => Finset.mem_erase.2 ⟨hb, Finset.mem_univ _⟩
  let C : MultilinearMap ℂ X (X a) :=
    { toFun := fun x => (∏ b ∈ S, (B b).repr (x b) (t b)) • x a
      map_update_add' := by
        intro _ x i y z
        by_cases hi : i = a
        · subst hi
          have hp : ∀ [DecidableEq α] (u : X i),
              (∏ b ∈ S, (B b).repr (Function.update x i u b) (t b)) =
              ∏ b ∈ S, (B b).repr (x b) (t b) := fun u =>
            Finset.prod_congr rfl fun b hb => by rw [Function.update_of_ne (hSne b hb)]
          rw [hp, hp, hp, Function.update_self, Function.update_self, Function.update_self, smul_add]
        · have hia : i ∈ S := hSmem i hi
          have hp : ∀ [DecidableEq α] (u : X i),
              (∏ b ∈ S, (B b).repr (Function.update x i u b) (t b)) =
              (B i).repr u (t i) * ∏ b ∈ S.erase i, (B b).repr (x b) (t b) := by
            intro _ u
            rw [← Finset.mul_prod_erase _ _ hia, Function.update_self]
            congr 1
            exact Finset.prod_congr rfl fun b hb => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hb)]
          rw [hp, hp, hp, Function.update_of_ne (Ne.symm hi), Function.update_of_ne (Ne.symm hi),
            Function.update_of_ne (Ne.symm hi), map_add, Finsupp.add_apply, add_mul, add_smul]
      map_update_smul' := by
        intro _ x i c y
        by_cases hi : i = a
        · subst hi
          have hp : ∀ [DecidableEq α] (u : X i),
              (∏ b ∈ S, (B b).repr (Function.update x i u b) (t b)) =
              ∏ b ∈ S, (B b).repr (x b) (t b) := fun u =>
            Finset.prod_congr rfl fun b hb => by rw [Function.update_of_ne (hSne b hb)]
          rw [hp, hp, Function.update_self, Function.update_self, smul_comm]
        · have hia : i ∈ S := hSmem i hi
          have hp : ∀ [DecidableEq α] (u : X i),
              (∏ b ∈ S, (B b).repr (Function.update x i u b) (t b)) =
              (B i).repr u (t i) * ∏ b ∈ S.erase i, (B b).repr (x b) (t b) := by
            intro _ u
            rw [← Finset.mul_prod_erase _ _ hia, Function.update_self]
            congr 1
            exact Finset.prod_congr rfl fun b hb => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hb)]
          rw [hp, hp, Function.update_of_ne (Ne.symm hi), Function.update_of_ne (Ne.symm hi), map_smul,
            Finsupp.smul_apply, smul_eq_mul, mul_assoc, mul_smul] }
  let C' := PiTensorProduct.lift C
  have hC : ∀ y, C' y = 0 → (Bt.repr y) t = 0 := by
    intro y hy
    have key : ∀ y, (B a).repr (C' y) (t a) = Bt.repr y t := by
      intro y
      induction y using PiTensorProduct.induction_on with
      | smul_tprod r x =>
        simp only [map_smul, Finsupp.smul_apply, smul_eq_mul]
        congr 1
        simp only [C', PiTensorProduct.lift.tprod, Bt, Basis.piTensorProduct_repr_tprod_apply]
        show (B a).repr ((∏ b ∈ S, (B b).repr (x b) (t b)) • x a) (t a) = _
        rw [map_smul, Finsupp.smul_apply, smul_eq_mul]
        exact Finset.prod_erase_mul _ _ (Finset.mem_univ a)
      | add y z hy hz => simp only [map_add, Finsupp.add_apply, hy, hz]
    rw [← key, hy, map_zero, Finsupp.zero_apply]
  have hequi : ∀ (κ : Γ a) y, C' (piTensor ρ (Pi.mulSingle a κ) y) = ρ a κ (C' y) := by
    intro κ y
    induction y using PiTensorProduct.induction_on with
    | smul_tprod r x =>
      simp only [map_smul, piTensor_tprod, C', PiTensorProduct.lift.tprod]
      congr 1
      show (∏ b ∈ S, (B b).repr (ρ b (Pi.mulSingle a κ b) (x b)) (t b)) •
          ρ a (Pi.mulSingle a κ a) (x a) = ρ a κ ((∏ b ∈ S, (B b).repr (x b) (t b)) • x a)
      rw [Pi.mulSingle_eq_same, map_smul]
      congr 1
      exact Finset.prod_congr rfl fun b hb => by
        rw [Pi.mulSingle_eq_of_ne (Finset.ne_of_mem_erase hb), map_one, Module.End.one_apply]
    | add y z hy hz => simp only [map_add, hy, hz]
  refine ⟨C' w, GlobalTheory.Parabolic.mem_fixed.2 fun κ hκ => ?_, fun h => ht (hC w h)⟩
  rw [← hequi]
  congr 1
  refine hw _ fun b => ?_
  by_cases hb : b = a
  · subst hb; simpa using hκ
  · rw [Pi.mulSingle_eq_of_ne hb]; exact one_mem _
set_option maxHeartbeats 1000000 in
private theorem exists_parInd_fixed_ne_zero_of_subquotient (e : (Σ a, m a) ≃ n) {X : α → Type} [∀ a, AddCommGroup (X a)]
    [∀ a, Module ℂ (X a)] (σ : ∀ a, Representation ℂ (GL (m a) k) (X a)) {V : Type} [AddCommGroup V] [Module ℂ V]
    {π : Representation ℂ (GL n k) V} (h : GlobalTheory.SmGL.IsSubquotient π (multiProd e σ))
    (hv : ∃ v ∈ fixed π (KO k n), v ≠ 0) :
    ∃ f ∈ fixed (parInd e (piTensor σ)) (KO k n), f ≠ 0 := by
  obtain ⟨v, hv, hv0⟩ := hv
  have hK : IsCompact (KO k n : Set (GL n k)) := GlobalTheory.SplitFlip.isCompact_KO
  have hρ : IsSmooth (multiProd e σ) := isSmooth_parInd e _
  have hπ : IsSmooth π := GlobalTheory.SmGL.IsSubquotient.isSmooth h hρ
  obtain ⟨S, f, hf⟩ := h
  have hS : IsSmooth S.toRepresentation := by
    intro x
    have : {g | S.toRepresentation g x = x} = {g | (multiProd e σ) g x.1 = x.1} := by
      ext g; exact Subtype.ext_iff
    rw [this]; exact hρ x.1
  obtain ⟨u, rfl⟩ := hf v
  obtain ⟨u', hu'⟩ : ∃ u', u' = GlobalTheory.LocGL.idem hS hK u := ⟨_, rfl⟩
  have hu'fix : u' ∈ fixed S.toRepresentation (KO k n) := hu' ▸ GlobalTheory.LocGL.idem_mem hS hK u
  have hfu'fix : f u' ∈ fixed π (KO k n) := GlobalTheory.Parabolic.mem_fixed.2 fun κ hκ => by
    rw [← f.isIntertwining, GlobalTheory.Parabolic.mem_fixed.1 hu'fix κ hκ]
  have hmap : ∀ y ∈ twKer S.toRepresentation (KO k n) 1, f y ∈ twKer π (KO k n) 1 := by
    intro y hy
    refine Submodule.span_induction (p := fun y _ => f y ∈ twKer π (KO k n) 1) ?_ ?_ ?_ ?_ hy
    · rintro _ ⟨κ, x, rfl⟩
      refine Submodule.subset_span ⟨κ, f x, ?_⟩
      rw [map_sub, map_smul, f.isIntertwining]
    · simp
    · intro x y _ _ hx hy; rw [map_add]; exact add_mem hx hy
    · intro c x _ hx; rw [map_smul]; exact Submodule.smul_mem _ _ hx
  have h1 : u - u' ∈ twKer S.toRepresentation (KO k n) 1 := by
    rw [← GlobalTheory.LocGL.idem_eq_zero_iff hS hK, map_sub, GlobalTheory.LocGL.idem_of_mem hS hK hu'fix, ← hu', sub_self]
  have h2 : f u - f u' ∈ twKer π (KO k n) 1 := map_sub f u u' ▸ hmap _ h1
  have h4 : f u - f u' = 0 :=
    Submodule.disjoint_def.1 (GlobalTheory.LocGL.isCompl_fixed_twKer hπ hK).disjoint _ (sub_mem hv hfu'fix) h2
  have hfu : f u' = f u := (sub_eq_zero.1 h4).symm
  have hu'0 : u' ≠ 0 := fun h0 => hv0 (by rw [← hfu, h0, map_zero])
  have hfixI : (u' : IndSp e (piTensor σ)) ∈ fixed (parInd e (piTensor σ)) (KO k n) :=
    GlobalTheory.Parabolic.mem_fixed.2 fun κ hκ => by
      have happ : ((S.toRepresentation κ u' : S.toSubmodule) : IndSp e (piTensor σ)) = parInd e (piTensor σ) κ u' := rfl
      rw [← happ, GlobalTheory.Parabolic.mem_fixed.1 hu'fix κ hκ]
  exact ⟨_, hfixI, fun h0 => hu'0 (Subtype.ext h0)⟩
end GlobalTheory.LocLanglands.SphFac
end
end

set_option autoImplicit false
open NumberField IsDedekindDomain ValuativeRel Matrix Polynomial Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.WeilDeligne GlobalTheory.LocLanglands GlobalTheory.Published
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.LocLanglands GlobalTheory.LocLanglands.SphFac
open GlobalTheory.SplitRead GlobalTheory.StepData GlobalTheory.SmGL.DepthZero
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {n : Type} [Fintype n] [DecidableEq n]
  {α : Type} {m : α → Type} [Fintype α] [LinearOrder α] [∀ a, Fintype (m a)] [∀ a, DecidableEq (m a)]
namespace GlobalTheory.LocLanglands.SphFac
theorem _root_.solution (e : (Σ a, m a) ≃ n) {X : α → Type} [∀ a, AddCommGroup (X a)]
    [∀ a, Module ℂ (X a)] (σ : ∀ a, Representation ℂ (GL (m a) k) (X a)) {V : Type} [AddCommGroup V] [Module ℂ V]
    {π : Representation ℂ (GL n k) V} (h : GlobalTheory.SmGL.IsSubquotient π (multiProd e σ))
    (hv : ∃ v ∈ fixed π (KO k n), v ≠ 0) (a : α) : ∃ v ∈ fixed (σ a) (KO k (m a)), v ≠ 0 := by
  obtain ⟨f, hf, hf0⟩ := exists_parInd_fixed_ne_zero_of_subquotient e σ h hv
  obtain ⟨w, hw0, hw⟩ := exists_fixed_of_parInd_KO e (piTensor σ) hf hf0
  exact exists_fixed_ne_zero_of_piTensor_fixed σ (fun a => KO k (m a)) hw0 hw a
end GlobalTheory.LocLanglands.SphFac
