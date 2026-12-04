-- Prove2me | solution 1 for Formalism.L2.KerInert.MModelS.ePartS
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T14:26:03.136352+00:00
-- url     : https://prove2.me/submissions/ee3f27c7-982c-4a5f-826d-e4649f841ed2

import Definitions.hex_a8.hex_5a.Def_Formalism_LocalToGlobal_InertKernelTheory_OneCopyTh1S
import Definitions.hex_b3.hex_2c.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_MMModel
import Definitions.hex_b4.hex_e8.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_SigmaAlg
import Definitions.hex_02.hex_78.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_AnalyticIdentityTheorems_LatticeOnly
import Definitions.hex_0a.hex_05.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_MMModelS
import Theorems.hex_da.hex_91.Thm_Formalism_ELL_FormalGroupPointsTorsion_key
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb
import Theorems.hex_ed.hex_1e.Thm_Formalism_FG_FormalGroupCoefficients_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_33.hex_3e.Thm_Formalism_G_LogP_hb0
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_42.hex_28.Thm_Formalism_L2_KerInert_MModel_X_mul_shift
import Theorems.hex_07.hex_04.Thm_Formalism_L2_KerInert_MModel_param
import Theorems.hex_dc.hex_f3.Thm_Formalism_L2_KerInert_MModel_scaleVC_smul
import Theorems.hex_2f.hex_ae.Thm_Formalism_L2_KerInert_MModel_sig_at
import Theorems.hex_88.hex_ae.Thm_Formalism_L2_KerInert_ModelP_X_mul_shift
import Theorems.hex_dd.hex_f4.Thm_Formalism_L2_KerInert_Sigma_wpReg_eq
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul
import Theorems.hex_f2.hex_62.Thm_Formalism_L2_Th1_A_IsDer_map_neg
import Theorems.hex_d1.hex_bd.Thm_Formalism_L2_Th1_A_IsDer_map_one
import Theorems.hex_8b.hex_3b.Thm_Formalism_L2_Th1_A_IsDer_toDerivation_apply
import Theorems.hex_d6.hex_24.Thm_Formalism_L2_Th1_A_dLDR_apply
import Theorems.hex_34.hex_e9.Thm_Formalism_L2_Th1_A_dLD_apply
import Theorems.hex_0e.hex_7c.Thm_Formalism_L2_Th1_A_shortInv
import Theorems.hex_2f.hex_c6.Thm_Formalism_L2_Th1_B_Fs_X_ne_zero
import Theorems.hex_43.hex_84.Thm_Formalism_L2_Th1_B_Iso_fExp_zero
import Theorems.hex_94.hex_ac.Thm_Formalism_L2_Th1_B_Jets_key
import Theorems.hex_31.hex_08.Thm_Formalism_L2_Th1_B_ParO_fExp_zero
import Theorems.hex_63.hex_63.Thm_Formalism_L2_Th1_B_constantCoeff_fExp
import Theorems.hex_43.hex_a7.Thm_Formalism_L2_Th1_B_fExp_add
import Theorems.hex_23.hex_e8.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_subst
import Theorems.hex_88.hex_a3.Thm_Formalism_L2_Th1_D_CurveNormEndomorphisms_wpReg_eq
import Theorems.hex_0a.hex_35.Thm_Formalism_L2_Th1_D_FAux_cc_phFF
import Theorems.hex_e4.hex_2d.Thm_Formalism_L2_Th1_D_Pair_cc_lgF
import Theorems.hex_f3.hex_36.Thm_Formalism_L2_Th1_E_TransW_Sim_symm
import Theorems.hex_49.hex_3d.Thm_Formalism_L2_Th1_E_TransW_Sim_trans
import Theorems.hex_b2.hex_3e.Thm_Formalism_L2_Th1_F_CmBy_ne_zero
import Theorems.hex_a5.hex_09.Thm_Formalism_L2_Th1_F_EndoZ_T_congr
import Theorems.hex_48.hex_e5.Thm_Formalism_L2_Th1_F_LegendreModelEllipticTorsion_key
import Theorems.hex_fc.hex_9e.Thm_Formalism_L2_Th1_F_Universal_IsU_congr
import Theorems.hex_27.hex_7d.Thm_Formalism_L2_Th1_F_seriesScale
import Theorems.hex_d8.hex_fc.Thm_Formalism_L2_Th1_F_sigmaScale
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_86.hex_18.Thm_Formalism_LT_InvIntP_key
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_67.hex_1d.Thm_Formalism_MainNotions_ShortIntervalPrimes_zero_ne_one
import Theorems.hex_55.hex_01.Thm_Formalism_landauIteratedDerivatives_key
import Theorems.hex_24.hex_4b.Thm_P2M_Formalism_BasicNotions_Examples__Tame_Near_congr_94ffc6fcca87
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
import Theorems.hex_21.hex_63.Thm_P2M_Formalism_L2_KerInert_MC_subst_C__b914c0e20918
import Theorems.hex_27.hex_f8.Thm_P2M_Formalism_L2_Th1_C_USideA_subst_C__a942db7ebe55
import Theorems.hex_5f.hex_b3.Thm_PI_RayBoundIQW_key
import Theorems.hex_fc.hex_e3.Thm_ReciprocityTheory_ChartRestriction_L1_Cg_symm
import Theorems.hex_24.hex_e0.Thm_ReciprocityTheory_ChartRestriction_L1_Cg_trans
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



set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.MModelS
open PowerSeries
open Formalism.L2.Th1.A (shortW logSer expSer wpReg)
open Formalism.L2.KerInert.MModel (scaleVC scaleVC_smul param sig_at X_mul_shift)
variable {p : ℕ} [Fact p.Prime]
open Formalism.L2.Th1.B (fExp fExp_add constantCoeff_fExp)
namespace Formalism.L2.KerInert.MModelS
theorem _root_.solution (h5 : 5 ≤ p) (g2 g3 ε s2 a : ℂ_[p]) (hε0 : ε ≠ 0) (ha0 : a ≠ 0) (lam : Formalism.MainNotions.TaylorLogMetric.Qbar →+* ℂ_[p])
    (Λ : AddSubgroup ℂ) (C : WeierstrassCurve.VariableChange ℂ_[p]) (wq : PowerSeries ℂ_[p])
    (hsg : Formalism.MainNotions.TaylorLogMetric.sgSer lam Λ =
      Formalism.L2.Th1.B.sgStar ((a * ε) ^ 2 * s2) (Formalism.L2.Th1.F.pOf ((a * ε) ^ 4 * g2) ((a * ε) ^ 6 * g3)))
    (hu1 : ‖((C.u⁻¹ : ℂ_[p]ˣ) : ℂ_[p]) * a‖ = 1) (h : PowerSeries ℂ_[p]) (hh0 : constantCoeff h = 0)
    (hhI : ∀ n, ‖coeff n h‖ ≤ 1)
    (hlog : PowerSeries.C (((C.u⁻¹ : ℂ_[p]ˣ) : ℂ_[p])) *
      (Formalism.MainNotions.TaylorLogMetric.flog (C • Formalism.MainNotions.TaylorLogMetric.wModel lam Λ) wq).subst h = PowerSeries.C a⁻¹ * Formalism.InvariantFactorPaths.G7.lgF ℂ_[p] p) :
    ∃ Uu : PowerSeries ℂ_[p], (∀ n, Formalism.MainNotions.TaylorLogMetric.IsIntP (coeff n Uu)) ∧
      (Formalism.MainNotions.TaylorLogMetric.ePhi1 lam Λ C wq)⁻¹.subst h = Uu * fExp (ι := Unit) (Formalism.L2.Th1.D.phFF p g2 g3 s2 ε) := by
  have hp2 : 2 ≤ p := by omega
  set ep : ℂ_[p] := ((C.u⁻¹ : ℂ_[p]ˣ) : ℂ_[p]) with hep
  have hep0 : ep ≠ 0 := Units.ne_zero _
  set fl := Formalism.MainNotions.TaylorLogMetric.flog (C • Formalism.MainNotions.TaylorLogMetric.wModel lam Λ) wq with hfl
  have hfl0 : constantCoeff fl = 0 := by
    rw [hfl, ← coeff_zero_eq_constantCoeff_apply, Formalism.MainNotions.TaylorLogMetric.flog, coeff_mk, if_pos rfl]
  set b : PowerSeries ℂ_[p] := PowerSeries.C ep * fl with hb
  have hb0 : constantCoeff b = 0 := by rw [hb, map_mul, hfl0, mul_zero]
  have hbS : HasSubst b := HasSubst.of_constantCoeff_zero' hb0
  have hhS : HasSubst h := HasSubst.of_constantCoeff_zero' hh0
  set sg := Formalism.MainNotions.TaylorLogMetric.sgSer lam Λ with hsgdef
  have hsg0 : constantCoeff sg = 0 := by
    rw [hsg]; simp [Formalism.L2.Th1.B.sgStar, Formalism.L2.Th1.B.sigma]
  set E := Formalism.MainNotions.TaylorLogMetric.ePhi1 lam Λ C wq with hE
  set l := Formalism.InvariantFactorPaths.G7.lgF ℂ_[p] p with hl
  have hl0 : constantCoeff l = 0 := Formalism.L2.Th1.D.Pair.cc_lgF hp2
  set q : PowerSeries ℂ_[p] := PowerSeries.C a⁻¹ * l with hq
  have hq0 : constantCoeff q = 0 := by rw [hq, map_mul, hl0, mul_zero]
  have hqS : HasSubst q := HasSubst.of_constantCoeff_zero' hq0

  have hA : PowerSeries.C ep * X * E = sg.subst b := by
    ext n
    rcases n with _ | n
    · rw [coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply, map_mul, map_mul,
        constantCoeff_X, mul_zero, zero_mul]
      exact (constantCoeff_subst_eq_zero hb0 _ hsg0).symm
    · rw [show PowerSeries.C ep * X * E = X * (PowerSeries.C ep * E) by ring, coeff_succ_X_mul, coeff_C_mul, hE]
      simp only [Formalism.MainNotions.TaylorLogMetric.ePhi1, coeff_mk, PowerSeries.algebraMap_eq]
      rw [← hep, ← mul_assoc, mul_inv_cancel₀ hep0, one_mul]

  have hB : PowerSeries.C ep * h * E.subst h = sg.subst q := by
    have e1 : (PowerSeries.C ep * X * E).subst h = PowerSeries.C ep * h * E.subst h := by
      rw [subst_mul hhS, subst_mul hhS, Formalism.L2.KerInert.MC.subst_C' hh0, subst_X hhS]
    have e2 : PowerSeries.subst h (PowerSeries.subst b sg) = sg.subst q := by
      rw [subst_comp_subst_apply hbS hhS, hb, subst_mul hhS, Formalism.L2.KerInert.MC.subst_C' hh0, hlog]
    rw [← e1, hA, e2]

  have hC : sg.subst q = PowerSeries.C a⁻¹ * X * fExp (-Formalism.L2.Th1.D.phFF p g2 g3 s2 ε) := by
    have hP0 : Formalism.L2.Th1.F.pOf g2 g3 = wpReg (shortW g2 g3) := by
      rw [Formalism.L2.KerInert.Sigma.wpReg_eq, (Formalism.L2.Th1.A.shortInv ℂ_[p] g2 g3).2.1,
        (Formalism.L2.Th1.A.shortInv ℂ_[p] g2 g3).2.2.1]
    have hsc : PowerSeries.C (a * ε) * sg =
        PowerSeries.rescale (a * ε) (Formalism.L2.Th1.B.sgStar s2 (wpReg (shortW g2 g3))) := by
      rw [hsg, (Formalism.L2.Th1.F.seriesScale ℂ_[p] g2 g3 (a * ε)).2.2.2.1, ← hP0]
      exact (Formalism.L2.Th1.F.sigmaScale ℂ_[p] (Formalism.L2.Th1.F.pOf g2 g3) s2 (a * ε)).2
    have hεX : HasSubst ((a * ε) • (X : PowerSeries ℂ_[p])) := HasSubst.X'.smul' (a * ε)
    have hqq : PowerSeries.C (a * ε) * q = PowerSeries.C ε * l := by
      rw [hq, ← mul_assoc, ← map_mul]
      congr 2
      field_simp
    have key : (PowerSeries.C (a * ε) * sg).subst q =
        (PowerSeries.rescale (a * ε) (Formalism.L2.Th1.B.sgStar s2 (wpReg (shortW g2 g3)))).subst q := by rw [hsc]
    rw [subst_mul hqS, Formalism.L2.KerInert.MC.subst_C' hq0, rescale_eq_subst, subst_comp_subst_apply hεX hqS,
      subst_smul hqS, subst_X hqS, smul_eq_C_mul, hqq, sig_at h5 g2 g3 s2 ε] at key
    have hc0 : (PowerSeries.C (a * ε) : PowerSeries ℂ_[p]) ≠ 0 := by
      intro h0; apply mul_ne_zero ha0 hε0; simpa using congrArg (coeff 0) h0
    refine mul_left_cancel₀ hc0 (key.trans ?_)
    rw [← mul_assoc, ← mul_assoc, ← map_mul]
    congr 3
    field_simp

  set hq' : PowerSeries ℂ_[p] := PowerSeries.mk fun n => coeff (n + 1) h with hhq
  have hX := X_mul_shift h hh0
  have hE2 : (PowerSeries.C (ep * a) * hq') * E.subst h = fExp (-Formalism.L2.Th1.D.phFF p g2 g3 s2 ε) := by
    have hC' := hB.trans hC
    have e3 : PowerSeries.C ep * h = X * (PowerSeries.C ep * hq') := by
      rw [hhq]; nth_rewrite 1 [hX]; ring
    rw [e3, mul_assoc, show PowerSeries.C a⁻¹ * X * fExp (-Formalism.L2.Th1.D.phFF p g2 g3 s2 ε) =
      X * (PowerSeries.C a⁻¹ * fExp (-Formalism.L2.Th1.D.phFF p g2 g3 s2 ε)) by ring] at hC'
    have hC2 := mul_left_cancel₀ (X_ne_zero (R := ℂ_[p])) hC'
    have e4 : (PowerSeries.C (ep * a) * hq') * E.subst h =
        PowerSeries.C a * (PowerSeries.C ep * hq' * E.subst h) := by
      rw [map_mul]; ring
    rw [e4, hC2, ← mul_assoc, ← map_mul, mul_inv_cancel₀ ha0, map_one, one_mul]
  refine ⟨PowerSeries.C (ep * a) * hq', fun n => ?_, ?_⟩
  · show ‖coeff n (PowerSeries.C (ep * a) * hq')‖ ≤ 1
    rw [coeff_C_mul, hhq, coeff_mk, norm_mul, hu1, one_mul]
    exact hhI (n + 1)
  · have hph0 := Formalism.L2.Th1.D.FAux.cc_phFF (K := ℂ_[p]) hp2 g2 g3 s2 ε
    set Uu := PowerSeries.C (ep * a) * hq' with hUu
    have hone : Uu * fExp (ι := Unit) (Formalism.L2.Th1.D.phFF p g2 g3 s2 ε) * E.subst h = 1 := by
      rw [mul_right_comm, hE2, ← fExp_add (by rw [map_neg]; exact neg_eq_zero.2 hph0) hph0, neg_add_cancel]
      exact Formalism.L2.Th1.B.Iso.fExp_zero
    have hcc : constantCoeff E ≠ 0 := by
      intro h0
      have := congrArg constantCoeff hone
      rw [map_mul, show constantCoeff (E.subst h) = 0 from constantCoeff_subst_eq_zero hh0 _ h0, mul_zero,
        map_one] at this
      exact zero_ne_one this
    have hinv : (E⁻¹).subst h * E.subst h = 1 := by
      rw [← subst_mul hhS, PowerSeries.inv_mul_cancel _ hcc, ← coe_substAlgHom hhS, map_one]
    calc (E⁻¹).subst h = (E⁻¹).subst h * (Uu * fExp (ι := Unit) (Formalism.L2.Th1.D.phFF p g2 g3 s2 ε) * E.subst h) := by
          rw [hone, mul_one]
      _ = Uu * fExp (ι := Unit) (Formalism.L2.Th1.D.phFF p g2 g3 s2 ε) * ((E⁻¹).subst h * E.subst h) := by ring
      _ = _ := by rw [hinv, mul_one]
end Formalism.L2.KerInert.MModelS
