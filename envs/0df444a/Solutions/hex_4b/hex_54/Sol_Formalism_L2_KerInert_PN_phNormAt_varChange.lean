-- Prove2me | solution 1 for Formalism.L2.KerInert.PN.phNormAt_varChange
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T18:04:11.614579+00:00
-- url     : https://prove2.me/submissions/b8cbfa81-9c6a-4f86-9f50-859e57b05b1a

import Definitions.hex_30.hex_f5.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_EndInt
import Definitions.hex_dc.hex_d0.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsBeW
import Definitions.hex_70.hex_c2.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_FinalC
import Definitions.hex_b4.hex_57.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_HasCMByStable
import Definitions.hex_b3.hex_02.Def_Formalism_LocalToGlobal_TorsionIntegrality_SecondCoefficientNorms_SecondCoeffConsistency
import Definitions.hex_dd.hex_44.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OneLetterGaussSharpTranslateHolds
import Definitions.hex_33.hex_ff.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_PhNorm
import Theorems.hex_cb.hex_af.Thm_P2M_Formalism_L2_KerInert_PN_subst_sub__e2832c0549be
import Theorems.hex_a6.hex_de.Thm_P2M_Formalism_L2_KerInert_PN_subst_smul__9a42437e65ee
import Theorems.hex_b9.hex_d9.Thm_Formalism_L2_KerInert_PN_lg_intsmul
import Theorems.hex_c9.hex_fe.Thm_Formalism_L2_KerInert_PN_cong_phi
import Theorems.hex_c4.hex_2e.Thm_Formalism_DworkPowerSeriesWeights_phi_eq
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_38.hex_ef.Thm_Formalism_HC_Der_Rd_abel
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_5a.hex_a4.Thm_Formalism_HermitianLattices_GL2PrimeSums_TailSumsHookFormulaTorsion_abel
import Theorems.hex_46.hex_c9.Thm_Formalism_L2_KerInert_VC_intPS_compInv
import Theorems.hex_04.hex_3b.Thm_Formalism_L2_KerInert_VC_intPS_phi
import Theorems.hex_5b.hex_e5.Thm_Formalism_L2_KerInert_VC_mulBy_eq
import Theorems.hex_60.hex_9a.Thm_Formalism_L2_KerInert_VC_phi_eq
import Theorems.hex_99.hex_cf.Thm_Formalism_L2_PairingIndexBounds_Eq_J_Copies_phi
import Theorems.hex_08.hex_cd.Thm_Formalism_L2_Th1_A_IsDer_map_add
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul
import Theorems.hex_8b.hex_3b.Thm_Formalism_L2_Th1_A_IsDer_toDerivation_apply
import Theorems.hex_c3.hex_65.Thm_Formalism_L2_Th1_A_ZSer_log_cc
import Theorems.hex_dd.hex_9c.Thm_Formalism_L2_Th1_A_compInvSpec
import Theorems.hex_d6.hex_24.Thm_Formalism_L2_Th1_A_dLDR_apply
import Theorems.hex_34.hex_e9.Thm_Formalism_L2_Th1_A_dLD_apply
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_6c.hex_b0.Thm_Formalism_L2_Th1_C_Calc_lg_neg
import Theorems.hex_23.hex_e8.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_subst
import Theorems.hex_33.hex_0e.Thm_Formalism_L2_Th1_C_intSubst
import Theorems.hex_02.hex_63.Thm_Formalism_L2_Th1_C_lGSubst
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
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
end Field
section Cong
open Formalism.L2.Th1.C Formalism.L2.Th1.C.Pts
variable {K : Type} [Field K] [CharZero K] {R' : Subring K}
end Cong
section Transfer
open Formalism.L2.Th1.C Formalism.L2.Th1.C.Pts Formalism.L2.Th1.C.Calc
variable {K : Type} [Field K] [CharZero K] {R' : Subring K}
private lemma powerSeries_subst_X (f : K⟦X⟧) : PowerSeries.subst (X : K⟦X⟧) f = f := by
  rw [← one_smul K (X : K⟦X⟧), ← PowerSeries.rescale_eq_subst, PowerSeries.rescale_one, RingHom.id_apply]
private lemma intMv_coe_of_intPS {f : K⟦X⟧} (h : IntPS R' f) : IntMv R' (f : MvPowerSeries Unit K) := by
  intro n
  rw [Finsupp.unique_single n]
  exact h (n default)
private lemma constantCoeff_compInv (f : K⟦X⟧) : PowerSeries.constantCoeff (Formalism.L2.Th1.A.compInv f) = 0 := by
  unfold Formalism.L2.Th1.A.compInv
  split_ifs with h
  · exact h.choose_spec.1
  · simp
private lemma constantCoeff_subst_eq_zero_inert_coprime {a f : K⟦X⟧} (ha : PowerSeries.constantCoeff a = 0)
    (hf : PowerSeries.constantCoeff f = 0) : PowerSeries.constantCoeff (PowerSeries.subst a f) = 0 := by
  obtain ⟨Q, hQ⟩ := PowerSeries.X_dvd_iff.mpr hf
  have hs := PowerSeries.HasSubst.of_constantCoeff_zero' ha
  rw [hQ, ← PowerSeries.coe_substAlgHom hs, map_mul, PowerSeries.coe_substAlgHom hs, PowerSeries.subst_X hs,
    map_mul, ha, zero_mul]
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
open Formalism.L2.Th1.C Formalism.L2.Th1.C.Pts Formalism.L2.Th1.C.Calc
variable {K : Type} [Field K] [CharZero K] {R' : Subring K}
namespace Formalism.L2.KerInert.PN
theorem _root_.solution (W : WeierstrassCurve K) (hW : CoeffIn R' W) (C : WeierstrassCurve.VariableChange K)
    (hu : ((C.u : Kˣ) : K) ∈ R') (hu' : ((C.u⁻¹ : Kˣ) : K) ∈ R') (hr : C.r ∈ R') (hs : C.s ∈ R') (ht : C.t ∈ R')
    (s2 c cb : K) (N : ℤ) (hN : c * cb = N)
    (hE : EndInt R' (Formalism.L2.Th1.A.logSer W) (Formalism.L2.Th1.A.expSer W) c)
    (h : PhNormAt R' (Formalism.L2.Th1.A.logSer W) (Formalism.L2.Th1.A.expSer W) (Formalism.L2.Th1.B.phW W s2) c cb) :
    PhNormAt R' (Formalism.L2.Th1.A.logSer (C • W)) (Formalism.L2.Th1.A.expSer (C • W))
      (Formalism.L2.Th1.B.phW (C • W) (((C.u⁻¹ : Kˣ) : K) ^ 2 * s2)) c cb := by
  have hφ0 : PowerSeries.constantCoeff (phi W C) = 0 := by
    rw [Formalism.L2.KerInert.VC.phi_eq]; simp
  have hφ := PowerSeries.HasSubst.of_constantCoeff_zero' hφ0
  have h1 : PowerSeries.coeff 1 (phi W C) = ((C.u : Kˣ) : K) := by
    rw [Formalism.L2.KerInert.VC.phi_eq, show (1 : ℕ) = 0 + 1 from rfl, PowerSeries.coeff_succ_X_mul,
      PowerSeries.coeff_zero_eq_constantCoeff_apply]
    simp [Formalism.L2.KerInert.VC.vv, PowerSeries.constantCoeff_invOfUnit]
  have huu : ((C.u : Kˣ) : K) * ((C.u⁻¹ : Kˣ) : K) = 1 := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have spec := Formalism.L2.Th1.A.compInvSpec K (phi W C) hφ0 (by rw [h1]; exact (C.u).isUnit)
  have hψ0 : PowerSeries.constantCoeff (Formalism.L2.Th1.A.compInv (phi W C)) = 0 := spec.1
  have hψ := PowerSeries.HasSubst.of_constantCoeff_zero' hψ0
  have hψI : IntPS R' (Formalism.L2.Th1.A.compInv (phi W C)) :=
    Formalism.L2.KerInert.VC.intPS_compInv (R' := R') (hf := Formalism.L2.KerInert.VC.intPS_phi W hW C hu hr hs ht)
      (h0 := hφ0) (hui := hu') (h1 := h1) (huu := huu)
  have hψpt : IsPt R' ((Formalism.L2.Th1.A.compInv (phi W C) : K⟦X⟧) : MvPowerSeries Unit K) := ⟨hψ0, intMv_coe_of_intPS hψI⟩
  have hℓ0 : PowerSeries.constantCoeff (Formalism.L2.Th1.A.logSer W) = 0 := Formalism.L2.Th1.A.ZSer.log_cc (W := W)
  have hm0 : PowerSeries.constantCoeff (mulBy (Formalism.L2.Th1.A.logSer W) (Formalism.L2.Th1.A.expSer W) c) = 0 := by
    unfold mulBy
    exact constantCoeff_subst_eq_zero_inert_coprime (by simp [hℓ0]) (constantCoeff_compInv _)
  have hm := PowerSeries.HasSubst.of_constantCoeff_zero' hm0
  have hmψ0 : PowerSeries.constantCoeff (PowerSeries.subst (Formalism.L2.Th1.A.compInv (phi W C))
      (mulBy (Formalism.L2.Th1.A.logSer W) (Formalism.L2.Th1.A.expSer W) c)) = 0 := constantCoeff_subst_eq_zero_inert_coprime hψ0 hm0
  have hmψ := PowerSeries.HasSubst.of_constantCoeff_zero' hmψ0
  have hmψpt : IsPt R' ((PowerSeries.subst (Formalism.L2.Th1.A.compInv (phi W C))
      (mulBy (Formalism.L2.Th1.A.logSer W) (Formalism.L2.Th1.A.expSer W) c) : K⟦X⟧) : MvPowerSeries Unit K) :=
    ⟨hmψ0, Formalism.L2.Th1.C.intSubst K R' _ hE Unit _ hψpt⟩
  have hD := cong_phi W hW C hu hu' hr hs ht s2
  obtain ⟨D, hDdef⟩ : ∃ D : K⟦X⟧, D = PowerSeries.subst (phi W C)
      (Formalism.L2.Th1.B.phW (C • W) (((C.u⁻¹ : Kˣ) : K) ^ 2 * s2)) - Formalism.L2.Th1.B.phW W s2 := ⟨_, rfl⟩
  have hDLG : LG R' (D : MvPowerSeries Unit K) := by rw [hDdef]; exact hD
  have e1 : PowerSeries.subst (phi W C) (Formalism.L2.Th1.B.phW (C • W) (((C.u⁻¹ : Kˣ) : K) ^ 2 * s2)) =
      Formalism.L2.Th1.B.phW W s2 + D := by rw [hDdef]; ring
  have e2 : Formalism.L2.Th1.B.phW (C • W) (((C.u⁻¹ : Kˣ) : K) ^ 2 * s2) =
      PowerSeries.subst (Formalism.L2.Th1.A.compInv (phi W C)) (Formalism.L2.Th1.B.phW W s2 + D) := by
    rw [← e1, PowerSeries.subst_comp_subst_apply hφ hψ, spec.2.1, powerSeries_subst_X]
  have hadd : ∀ (a f g : K⟦X⟧), PowerSeries.HasSubst a →
      PowerSeries.subst a (f + g) = PowerSeries.subst a f + PowerSeries.subst a g := by
    intro a f g ha
    rw [← PowerSeries.coe_substAlgHom ha, map_add]
  have hL1 := Formalism.L2.Th1.C.lGSubst K R' _ h Unit _ hψpt
  have hL2 := Formalism.L2.Th1.C.lGSubst K R' _ hDLG Unit _ hmψpt
  have hL3 := lg_intsmul N (Formalism.L2.Th1.C.lGSubst K R' _ hDLG Unit _ hψpt)
  unfold PhNormAt Cong
  rw [Formalism.L2.KerInert.VC.mulBy_eq, ← PowerSeries.subst_comp_subst_apply hφ hmψ, e1, hadd _ _ _ hmψ,
    ← PowerSeries.subst_comp_subst_apply hm hψ]
  rw [e2]
  rw [hadd _ _ _ hψ, hN]
  have e3 : PowerSeries.subst (Formalism.L2.Th1.A.compInv (phi W C))
      (PowerSeries.subst (mulBy (Formalism.L2.Th1.A.logSer W) (Formalism.L2.Th1.A.expSer W) c) (Formalism.L2.Th1.B.phW W s2)
        - (N : K) • Formalism.L2.Th1.B.phW W s2) =
      PowerSeries.subst (Formalism.L2.Th1.A.compInv (phi W C))
        (PowerSeries.subst (mulBy (Formalism.L2.Th1.A.logSer W) (Formalism.L2.Th1.A.expSer W) c) (Formalism.L2.Th1.B.phW W s2))
      - (N : K) • PowerSeries.subst (Formalism.L2.Th1.A.compInv (phi W C)) (Formalism.L2.Th1.B.phW W s2) := by
    rw [subst_sub' hψ0, subst_smul' hψ0]
  rw [hN] at hL1
  rw [e3] at hL1
  have := Formalism.L2.Th1.C.Calc.lg_add (Formalism.L2.Th1.C.Calc.lg_add hL1 hL2) (Formalism.L2.Th1.C.Calc.lg_neg hL3)
  convert this using 1
  rw [smul_add]
  abel
end Formalism.L2.KerInert.PN
