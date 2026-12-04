-- Prove2me | solution 1 for Formalism.L2.KerInert.PN.exp_rel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T16:45:20.984488+00:00
-- url     : https://prove2.me/submissions/85d569aa-d9bb-45ff-abd7-5cb7cebd3320

import Definitions.hex_30.hex_f5.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_EndInt
import Definitions.hex_dc.hex_d0.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsBeW
import Definitions.hex_70.hex_c2.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_FinalC
import Definitions.hex_b4.hex_57.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_HasCMByStable
import Definitions.hex_b3.hex_02.Def_Formalism_LocalToGlobal_TorsionIntegrality_SecondCoefficientNorms_SecondCoeffConsistency
import Definitions.hex_dd.hex_44.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OneLetterGaussSharpTranslateHolds
import Definitions.hex_33.hex_ff.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_PhNorm
import Theorems.hex_9c.hex_be.Thm_Formalism_L2_KerInert_PN_sgW_change
import Theorems.hex_be.hex_98.Thm_P2M_Formalism_L2_KerInert_PN_subst_rescale__3f320010881e
import Theorems.hex_f9.hex_2b.Thm_P2M_Formalism_L2_KerInert_PN_subst_neg__bb242dcb1356
import Theorems.hex_a6.hex_de.Thm_P2M_Formalism_L2_KerInert_PN_subst_smul__9a42437e65ee
import Theorems.hex_c4.hex_2e.Thm_Formalism_DworkPowerSeriesWeights_phi_eq
import Theorems.hex_b2.hex_76.Thm_Formalism_ELL_FormalGroupCubeJets_step1
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_ef.hex_00.Thm_Formalism_L2_KerInert_VC_log_phi
import Theorems.hex_60.hex_9a.Thm_Formalism_L2_KerInert_VC_phi_eq
import Theorems.hex_99.hex_cf.Thm_Formalism_L2_PairingIndexBounds_Eq_J_Copies_phi
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul
import Theorems.hex_f2.hex_62.Thm_Formalism_L2_Th1_A_IsDer_map_neg
import Theorems.hex_d1.hex_bd.Thm_Formalism_L2_Th1_A_IsDer_map_one
import Theorems.hex_8b.hex_3b.Thm_Formalism_L2_Th1_A_IsDer_toDerivation_apply
import Theorems.hex_c3.hex_65.Thm_Formalism_L2_Th1_A_ZSer_log_cc
import Theorems.hex_d6.hex_24.Thm_Formalism_L2_Th1_A_dLDR_apply
import Theorems.hex_34.hex_e9.Thm_Formalism_L2_Th1_A_dLD_apply
import Theorems.hex_1f.hex_a5.Thm_Formalism_L2_Th1_B_Jets_step1
import Theorems.hex_95.hex_52.Thm_Formalism_L2_Th1_B_curveSigma
import Theorems.hex_a2.hex_bc.Thm_Formalism_L2_Th1_B_expLogSubst
import Theorems.hex_23.hex_e8.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_subst
import Theorems.hex_f3.hex_36.Thm_Formalism_L2_Th1_E_TransW_Sim_symm
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
import Theorems.hex_7d.hex_54.Thm_P2M_Formalism_L2_Th1_A_subst_neg__662fad9e4892
import Theorems.hex_12.hex_6c.Thm_P2M_Formalism_L2_Th1_D_BiextensionSums_subst_neg__523ff3cbd5a4
import Theorems.hex_fc.hex_e3.Thm_ReciprocityTheory_ChartRestriction_L1_Cg_symm
import Theorems.hex_ab.hex_b1.Thm_ReciprocityTheory_Coh_Cx_Hom_H_cls
import Theorems.hex_2d.hex_67.Thm_ReciprocityTheory_Coh_Cx_Hom_Z_apply
import Theorems.hex_3d.hex_fa.Thm_ReciprocityTheory_Coh_Cx_Hom_comp_f
import Theorems.hex_48.hex_80.Thm_ReciprocityTheory_Coh_Cx_Hom_id_H
import Theorems.hex_04.hex_b3.Thm_ReciprocityTheory_Coh_Cx_Hom_id_f
import Theorems.hex_01.hex_47.Thm_ReciprocityTheory_Coh_Cx_cls_add
import Theorems.hex_28.hex_14.Thm_ReciprocityTheory_Coh_Cx_cls_d
import Theorems.hex_e0.hex_0a.Thm_ReciprocityTheory_Coh_Cx_cls_eq_zero_iff
import Theorems.hex_a3.hex_f8.Thm_ReciprocityTheory_Coh_Cx_cls_neg
import Theorems.hex_e5.hex_0b.Thm_ReciprocityTheory_Coh_Cx_cls_smul
import Theorems.hex_5c.hex_d8.Thm_ReciprocityTheory_Coh_Cx_cls_sub
import Theorems.hex_72.hex_c2.Thm_ReciprocityTheory_Coh_Cx_cls_zero
import Theorems.hex_dc.hex_81.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_Herbrand_Tmap_mk
import Theorems.hex_e9.hex_b3.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_Herbrand_dHom_apply
import Theorems.hex_b1.hex_29.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_Herbrand_kerMap_coe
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
attribute [local simp] Formalism.L2.Th1.A.IsDer.toDerivation_apply
attribute [local simp] Formalism.L2.Th1.A.dLDR_apply
attribute [local simp] Formalism.L2.Th1.A.dLD_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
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
attribute [local simp] ReciprocityTheory.Coh.Cx.Hom.H_cls
attribute [local simp] ReciprocityTheory.Coh.Cx.Hom.Z_apply
attribute [local simp] ReciprocityTheory.Coh.Cx.Hom.comp_f
attribute [local simp] ReciprocityTheory.Coh.Cx.Hom.id_H
attribute [local simp] ReciprocityTheory.Coh.Cx.Hom.id_f
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_add
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_d
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_eq_zero_iff
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_neg
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_smul
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_sub
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_zero
attribute [local simp] ReciprocityTheory.DiscreteGroups.LocalClassField.Herbrand.Tmap_mk
attribute [local simp] ReciprocityTheory.DiscreteGroups.LocalClassField.Herbrand.dHom_apply
attribute [local simp] ReciprocityTheory.DiscreteGroups.LocalClassField.Herbrand.kerMap_coe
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


section
open PowerSeries
noncomputable section
namespace Formalism.L2.KerInert.PN
open Formalism.L2.KerInert.VC
section Field
variable {K : Type} [Field K] [CharZero K] (W : WeierstrassCurve K) (C : WeierstrassCurve.VariableChange K)
private lemma subst_fExp' {a f : K⟦X⟧} (ha : PowerSeries.constantCoeff a = 0)
    (hf : PowerSeries.constantCoeff f = 0) :
    PowerSeries.subst a (Formalism.L2.Th1.B.fExp f) = Formalism.L2.Th1.B.fExp (PowerSeries.subst a f) :=
  (Formalism.L2.Th1.B.expLogSubst K Unit Unit (fun _ => a) (fun _ => ha)).1 f hf
end Field
section Cong
open Formalism.L2.Th1.C Formalism.L2.Th1.C.Pts
variable {K : Type} [Field K] [CharZero K] {R' : Subring K}
end Cong
section Transfer
open Formalism.L2.Th1.C Formalism.L2.Th1.C.Pts Formalism.L2.Th1.C.Calc
variable {K : Type} [Field K] [CharZero K] {R' : Subring K}
end Transfer
section Main
open Formalism.BasicNotions Formalism.MainNotions.GL3Theta Formalism.MainNotions.TaylorLogMetric NumberField Formalism.L2.KerInert.IwahoriBlocks
end Main
end Formalism.L2.KerInert.PN
namespace Formalism.L2.KerInert
end Formalism.L2.KerInert
end
end

set_option autoImplicit false
open PowerSeries
noncomputable section
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.PN
open Formalism.L2.KerInert.VC
variable {K : Type} [Field K] [CharZero K] (W : WeierstrassCurve K) (C : WeierstrassCurve.VariableChange K)
namespace Formalism.L2.KerInert.PN
theorem _root_.solution (s2 : K) :
    phi W C * Formalism.L2.Th1.B.fExp (-((Formalism.L2.Th1.B.phW (C • W) (((C.u⁻¹ : Kˣ) : K) ^ 2 * s2)).subst (phi W C))) =
      PowerSeries.C ((C.u : Kˣ) : K) * (X * Formalism.L2.Th1.B.fExp (-(Formalism.L2.Th1.B.phW W s2))) := by
  have hφ0 : PowerSeries.constantCoeff (phi W C) = 0 := by
    rw [Formalism.L2.KerInert.VC.phi_eq]; simp
  have hφ := PowerSeries.HasSubst.of_constantCoeff_zero' hφ0
  have hℓ0 : PowerSeries.constantCoeff (Formalism.L2.Th1.A.logSer W) = 0 := Formalism.L2.Th1.A.ZSer.log_cc (W := W)
  have hℓ0' : PowerSeries.constantCoeff (Formalism.L2.Th1.A.logSer (C • W)) = 0 :=
    Formalism.L2.Th1.A.ZSer.log_cc (W := C • W)
  have hℓ' := PowerSeries.HasSubst.of_constantCoeff_zero' hℓ0'
  have hcs := Formalism.L2.Th1.B.curveSigma K W s2
  have hcs' := Formalism.L2.Th1.B.curveSigma K (C • W) (((C.u⁻¹ : Kˣ) : K) ^ 2 * s2)
  have hnP0 : PowerSeries.constantCoeff
      (-Formalism.L2.Th1.B.phW (C • W) (((C.u⁻¹ : Kˣ) : K) ^ 2 * s2)) = 0 := by
    rw [map_neg, hcs'.1, neg_zero]
  have hul : ((C.u⁻¹ : Kˣ) : K) * ((C.u : Kˣ) : K) = 1 := by
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  have hcu0 : PowerSeries.constantCoeff (PowerSeries.C ((C.u : Kˣ) : K) * Formalism.L2.Th1.A.logSer W) = 0 := by
    simp [hℓ0]
  have step1 : phi W C * Formalism.L2.Th1.B.fExp
      (-((Formalism.L2.Th1.B.phW (C • W) (((C.u⁻¹ : Kˣ) : K) ^ 2 * s2)).subst (phi W C))) =
      PowerSeries.subst (phi W C)
        (X * Formalism.L2.Th1.B.fExp (-Formalism.L2.Th1.B.phW (C • W) (((C.u⁻¹ : Kˣ) : K) ^ 2 * s2))) := by
    rw [← PowerSeries.coe_substAlgHom hφ, map_mul, PowerSeries.coe_substAlgHom hφ,
      PowerSeries.subst_X hφ, subst_fExp' hφ0 hnP0, subst_neg' hφ0]
  have hsm : PowerSeries.C ((C.u : Kˣ) : K) *
      PowerSeries.rescale ((C.u⁻¹ : Kˣ) : K) (Formalism.L2.Th1.B.sgW W s2) =
      ((C.u : Kˣ) : K) • PowerSeries.rescale ((C.u⁻¹ : Kˣ) : K) (Formalism.L2.Th1.B.sgW W s2) :=
    (PowerSeries.smul_eq_C_mul _ _).symm
  rw [step1, ← hcs'.2.1, PowerSeries.subst_comp_subst_apply hℓ' hφ, Formalism.L2.KerInert.VC.log_phi,
    sgW_change, hsm, subst_smul' hcu0, subst_rescale' _ _ hcu0,
    ← mul_assoc (PowerSeries.C _) (PowerSeries.C _) (Formalism.L2.Th1.A.logSer W), ← map_mul PowerSeries.C,
    hul, map_one, one_mul, hcs.2.1]
  exact PowerSeries.smul_eq_C_mul _ _
end Formalism.L2.KerInert.PN
