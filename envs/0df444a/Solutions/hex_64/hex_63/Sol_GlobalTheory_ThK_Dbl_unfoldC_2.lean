-- Prove2me | solution 2 for GlobalTheory.ThK.Dbl.unfoldC
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T12:26:10.708515+00:00
-- url     : https://prove2.me/submissions/059b5445-7d13-4ae0-9fb8-da916743e166

import Definitions.hex_88.hex_20.Def_Development_WeilBound_ThetaLifts_LatticeBasics_Unfold0
import Definitions.hex_62.hex_38.Def_Development_WeilBound_ThetaLifts_LatticeBasics_FdEqZero
import Definitions.hex_7a.hex_b4.Def_Development_WeilBound_ThetaLifts_LatticeBasics_OffOpenAlt
import Definitions.hex_57.hex_c3.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_UnipotentGroups_UnipUGood
import Definitions.hex_9c.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnfoldingZeroMeanNormalizedSubgroup
import Definitions.hex_4c.hex_89.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TsumSetIntegralFundamentalDomainEqZeroByOrbits
import Definitions.hex_ef.hex_5f.Def_Development_WeilBound_ThetaLifts_LatticeBasics_UnfoldC
import Theorems.hex_a8.hex_a1.Thm_P2M_GlobalTheory_ThK_Dbl_Law_diag__9055cc9b790f
import Theorems.hex_4f.hex_bf.Thm_GlobalTheory_ThK_Dbl_Law_rmul_eq
import Theorems.hex_ad.hex_82.Thm_GlobalTheory_ThK_Dbl_neg_iff
import Theorems.hex_85.hex_88.Thm_GlobalTheory_ThK_Dbl_ratE_inj
import Theorems.hex_68.hex_5d.Thm_GlobalTheory_ThK_Dbl_mem_stab
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul
import Theorems.hex_c7.hex_ee.Thm_Formalism_L2_DIV_CoF_val_injective
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_88.hex_09.Thm_Formalism_MainNotions_Closed_imp
import Theorems.hex_eb.hex_d9.Thm_Formalism_MainNotions_FamP_Large_mono
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_28.hex_c3.Thm_GlobalTheory_AdelicU_ModerateGrowth_mul_right
import Theorems.hex_de.hex_5c.Thm_GlobalTheory_AdelicU_heightGL_one
import Theorems.hex_f1.hex_3d.Thm_GlobalTheory_AdelicU_height_one
import Theorems.hex_6d.hex_40.Thm_GlobalTheory_AdelicU_infEmb_tmul
import Theorems.hex_b0.hex_b7.Thm_GlobalTheory_AdelicU_restrictedEquiv_apply
import Theorems.hex_52.hex_c9.Thm_GlobalTheory_CMVal_coe_latticeSub
import Theorems.hex_5f.hex_2f.Thm_GlobalTheory_Doubling_flatSec_self
import Theorems.hex_33.hex_4e.Thm_GlobalTheory_Doubling_isTopologicalRing_tens
import Theorems.hex_c7.hex_f3.Thm_GlobalTheory_Doubling_unitFin_ideleAtInf
import Theorems.hex_b6.hex_ae.Thm_GlobalTheory_Doubling_unitFin_ideleAt_self
import Theorems.hex_34.hex_4b.Thm_GlobalTheory_Doubling_unitInf_ideleAt
import Theorems.hex_f3.hex_2d.Thm_GlobalTheory_Doubling_unitInf_ideleAtInf_self
import Theorems.hex_2e.hex_f6.Thm_GlobalTheory_Doubling_val_aOf
import Theorems.hex_a2.hex_23.Thm_GlobalTheory_Doubling_val_leviOf
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_d7.hex_9e.Thm_GlobalTheory_IndefiniteRowSideFullHecke_InvariantRadonFibre_fibreIntegral_mk
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_b5.hex_55.Thm_GlobalTheory_LFun_UnrAt_mul
import Theorems.hex_9c.hex_35.Thm_GlobalTheory_LFun_val_inv
import Theorems.hex_58.hex_cd.Thm_GlobalTheory_LFun_val_mul
import Theorems.hex_c0.hex_3a.Thm_GlobalTheory_LFun_val_one
import Theorems.hex_29.hex_89.Thm_GlobalTheory_LGrp_checkFun_apply
import Theorems.hex_c8.hex_ac.Thm_GlobalTheory_LGrp_checkFun_checkFun
import Theorems.hex_d1.hex_ea.Thm_GlobalTheory_LGrp_lFactor_singleton
import Theorems.hex_66.hex_1f.Thm_GlobalTheory_LGrp_lFactor_zero
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_26.hex_5b.Thm_GlobalTheory_OrbitUnfold_tsum_setIntegral_eq_zero
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_1d.hex_20.Thm_GlobalTheory_QNorm_admitted_mono
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_f1.hex_6f.Thm_GlobalTheory_SmGL_IsSmoothChar_mul
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_24.hex_f8.Thm_GlobalTheory_SplitFlip_CondLE_mul
import Theorems.hex_55.hex_56.Thm_GlobalTheory_SplitHecke_GInt_mul
import Theorems.hex_ac.hex_8d.Thm_GlobalTheory_SplitHecke_IntM_mul
import Theorems.hex_4a.hex_2e.Thm_GlobalTheory_ThK_Dbl_IsEmb_rat
import Theorems.hex_6e.hex_89.Thm_GlobalTheory_ThK_Dbl_IsPar_mul
import Theorems.hex_2a.hex_02.Thm_GlobalTheory_ThK_Dbl_Law_rat
import Theorems.hex_f6.hex_40.Thm_GlobalTheory_ThK_Dbl_continuous_detInv
import Theorems.hex_bb.hex_fb.Thm_GlobalTheory_ThK_Dbl_countable_ratU
import Theorems.hex_52.hex_40.Thm_GlobalTheory_ThK_Dbl_detInv_mul
import Theorems.hex_bd.hex_12.Thm_GlobalTheory_ThK_Dbl_detInv_rat
import Theorems.hex_b9.hex_0f.Thm_GlobalTheory_ThK_Dbl_mem_parabolic_GL2_iff
import Theorems.hex_8f.hex_f4.Thm_GlobalTheory_ThK_Dbl_norm_detInv
import Theorems.hex_cc.hex_95.Thm_GlobalTheory_UnfoldNormal_unfold_zero_mean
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
import Theorems.hex_e4.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_add
import Theorems.hex_42.hex_b8.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_cc
import Theorems.hex_fd.hex_07.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_eq_zero
import Theorems.hex_6f.hex_10.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_intCast
import Theorems.hex_cb.hex_3e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_inv
import Theorems.hex_6c.hex_e1.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_mul
import Theorems.hex_88.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_natCast
import Theorems.hex_b2.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_neg
import Theorems.hex_dd.hex_5b.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_one
import Theorems.hex_c7.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_sub
import Theorems.hex_1d.hex_5e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_zero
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
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.AdelicU.heightGL_one
attribute [local simp] GlobalTheory.AdelicU.height_one
attribute [local simp] GlobalTheory.AdelicU.infEmb_tmul
attribute [local simp] GlobalTheory.AdelicU.restrictedEquiv_apply
attribute [local simp] GlobalTheory.CMVal.coe_latticeSub
attribute [local simp] GlobalTheory.Doubling.flatSec_self
attribute [local simp] GlobalTheory.Doubling.unitFin_ideleAtInf
attribute [local simp] GlobalTheory.Doubling.unitFin_ideleAt_self
attribute [local simp] GlobalTheory.Doubling.unitInf_ideleAt
attribute [local simp] GlobalTheory.Doubling.unitInf_ideleAtInf_self
attribute [local simp] GlobalTheory.Doubling.val_aOf
attribute [local simp] GlobalTheory.Doubling.val_leviOf
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.IndefiniteRowSideFullHecke.InvariantRadonFibre.fibreIntegral_mk
attribute [local simp] GlobalTheory.LFun.val_inv
attribute [local simp] GlobalTheory.LFun.val_mul
attribute [local simp] GlobalTheory.LFun.val_one
attribute [local simp] GlobalTheory.LGrp.checkFun_apply
attribute [local simp] GlobalTheory.LGrp.checkFun_checkFun
attribute [local simp] GlobalTheory.LGrp.lFactor_singleton
attribute [local simp] GlobalTheory.LGrp.lFactor_zero
attribute [local simp] GlobalTheory.LocalLattice.hermPairing_apply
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
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_add
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_cc
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_eq_zero
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_intCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_inv
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_mul
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_natCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_neg
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_one
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_sub
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_zero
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
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.Dbl
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open GlobalTheory.Doubling (absE)
open PositivityTheory.ThKEnd (unipU IsCusp)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n : ℕ} {Y : Spc F E n}
  {χ : Chr F E} {z : ℂ} {f : G2 σ Y → ℂ} {e : UA σ Y.J × UA σ Y.J →* G2 σ Y}
open Classical
namespace GlobalTheory.ThK.Dbl
theorem _root_.solution (hO : OffOpen) (hU : PositivityTheory.ThKEnd.Grp.UnipUGood) {B : Base F E} {r s : ℕ} (hB : B.IsGood σ) (hY : Y.IsSkew σ B r s)
    (d0 : Y.J.det ≠ 0) [LocallyCompactSpace (UA σ Y.J)] [SecondCountableTopology (UA σ Y.J)] [T2Space (UA σ Y.J)]
    (hχ : IsHecke F E χ) (he : ∀ h h', IsEmb h h' (e (h, h'))) (ce : Continuous e) (cf : Continuous f) (hf : Law χ z f)
    {Ê : G2 σ Y → ℂ} (hs : ∀ x, HasSum (eisTerm f x) (Ê x)) {μ : Measure (UA σ Y.J)} {D : Set (UA σ Y.J)} (hμ : μ.IsHaarMeasure)
    (hD : IsFundamentalDomain (ratU σ Y.J) D μ) (hi : Integrable (fun g => f (e (1, g))) μ) {φ : UA σ Y.J → ℂ} (hφ : IsRapid φ)
    (hc : IsCusp Y φ) (h : UA σ Y.J) (hfin : ∑' q : Cos σ Y, ∫⁻ x in D, ‖eisTerm f (e (h, x)) q * detInv χ x * φ x‖ₑ ∂μ ≠ ⊤) :
    ∫ h' in D, Ê (e (h, h')) * detInv χ h' * φ h' ∂μ = ∫ g, f (e (1, g)) * detInv χ g * φ (h * g) ∂μ := by
  haveI := countable_ratU (σ := σ) (Y := Y)
  haveI := GlobalTheory.Doubling.isTopologicalRing_tens (F := F) (E := E) (R := AF F)
  haveI : Countable (rat2 σ Y) := by
    haveI : Countable E := Countable.of_equiv _ (Module.finBasis ℚ E).equivFun.toEquiv.symm
    haveI : Countable (Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) E) := inferInstanceAs (Countable (_ → _ → E))
    haveI : Countable (GL (Fin n ⊕ Fin n) E) := Units.val_injective.countable
    exact (Set.countable_range (Matrix.GeneralLinearGroup.map (n := Fin n ⊕ Fin n) (inclR (F := F) (E := E) (AF F)))).preimage
      Subtype.val_injective
  letI := cosAct he
  let T : Cos σ Y → UA σ Y.J → ℂ := fun q x => eisTerm f (e (h, x)) q * detInv χ x * φ x
  have cK : ∀ q, Continuous fun x => eisTerm f (e (h, x)) q * detInv χ x := fun q =>
    (cf.comp (continuous_const.mul (ce.comp (Continuous.prodMk_right h)))).mul (continuous_detInv hχ)
  have cT : ∀ q, Continuous (T q) := fun q => (cK q).mul hφ.1
  have sa : Summable fun q => ∫ x in D, T q x ∂μ := Summable.of_norm_bounded (ENNReal.summable_toReal hfin) fun q =>
    toReal_enorm (∫ x in D, T q x ∂μ) ▸ ENNReal.toReal_mono (ENNReal.ne_top_of_tsum_ne_top hfin q) (enorm_integral_le_lintegral_enorm _)
  have nd : ∀ (δ : ratU σ Y.J) q, Neg e (δ • q) ↔ Neg e q := fun δ q => by
    rw [neg_iff he, neg_iff he]
    have k : ∀ (δ η : ratU σ Y.J), δ • (Quotient.mk _ (ratE he η) : Cos σ Y) = Quotient.mk _ (ratE he (η * δ⁻¹)) := fun δ η =>
      congrArg (Quotient.mk _) (Subtype.ext (by simp [ratE, ← map_mul]))
    exact not_congr ⟨fun ⟨η, hη⟩ => ⟨η * δ⁻¹⁻¹, by rw [← k, hη, inv_smul_smul]⟩, fun ⟨η, hη⟩ => ⟨η * δ⁻¹, by rw [← k, hη]⟩⟩
  have neg : ∑' q, ∫ x in D, (if Neg e q then T q x else 0) ∂μ = 0 := by
    refine GlobalTheory.OrbitUnfold.tsum_setIntegral_eq_zero _ μ (ratU σ Y.J) (Cos σ Y) D hD (fun q x => if Neg e q then T q x else 0)
      (fun q => by split_ifs; exacts [(cT q).measurable, measurable_const]) (fun δ q x => ?_)
      (ne_top_of_le_ne_top hfin (ENNReal.tsum_le_tsum fun q => lintegral_mono fun x => by split_ifs; exacts [le_rfl, by simp]))
      fun q 𝓖 h𝓖 ig => ?_
    · rw [nd]
      refine if_congr Iff.rfl ?_ rfl
      change eisTerm f _ (rmul _ q) * _ * _ = _
      rw [hf.rmul_eq hχ, detInv_mul, detInv_rat hχ δ.2, one_mul, hφ.2.1 _ δ.2]
      simp [T, ratE, ← map_mul]
    by_cases hq : Neg e q
    swap
    · simp [hq]
    simp only [if_pos hq] at ig ⊢
    obtain ⟨U, u1, u2, u3, u4⟩ := hO F E σ B n Y r s hB hY e he _ q.out.2 hq
    obtain ⟨g, -⟩ := hU F E σ hB.cm n Y (.inr hY.skew) d0 U
    obtain ⟨κ, 𝓜, k1, k2, k3⟩ := g.ex
    have st := mem_stab he q
    have mv : ∀ δ x, q.out.1 * e (h, δ * x) = q.out.1 * e (1, δ) * q.out.1⁻¹ * (q.out.1 * e (h, x)) := fun δ x => by
      simp [mul_assoc, ← map_mul]
    refine GlobalTheory.UnfoldNormal.unfold_zero_mean _ μ _ (unipU σ Y U) (Set.Countable.mono (fun x hx => ((st x).1 hx).1)
      (Set.countable_coe_iff.1 countable_ratU)).to_subtype g.closed (fun δ hδ => u4 δ ((st δ).1 hδ).1 ((st δ).1 hδ).2) κ 𝓜 k1 ?_
      (by simp [k3]) _ φ (cK q).measurable hφ.1.measurable (fun m hm x => ?_) (fun δ hδ x => ?_)
      (fun δ hδ => hφ.2.1 δ ((st δ).1 hδ).1) (hc U u1 u2 κ 𝓜 k1 k2) 𝓖 h𝓖 ig
    · refine (Subgroup.ext fun m => ?_ : (ratU σ Y.J).subgroupOf (unipU σ Y U) =
        ((MulAction.stabilizer (ratU σ Y.J) q).map (ratU σ Y.J).subtype).subgroupOf (unipU σ Y U)) ▸ k2
      rw [Subgroup.mem_subgroupOf, Subgroup.mem_subgroupOf, st]
      exact ⟨fun h => ⟨h, mem_parabolic_GL2_iff.2 ((u3 m m.2).imp fun _ => And.left)⟩, And.left⟩
    · obtain ⟨t, t1, t2, t3⟩ := u3 m hm
      simp only [eisTerm]
      rw [mv, hf _ t _ t1, t2, detInv_mul, detInv, t3]; simp
    · simp only [eisTerm]
      rw [mv, hf.rat hχ ((st δ).1 hδ).2 (mul_mem (mul_mem q.out.2 ((he _ _).rat (one_mem _) ((st δ).1 hδ).1)) (inv_mem q.out.2)),
        detInv_mul, detInv_rat hχ ((st δ).1 hδ).1, one_mul]
  obtain ⟨C, hC⟩ := hφ.2.2 0
  let k : UA σ Y.J → ℂ := fun g => f (e (1, g)) * detInv χ g * φ (h * g)
  have ik : Integrable k μ := by
    simp only [k, mul_assoc]
    exact hi.mul_bdd (c := C) ((continuous_detInv hχ).mul (hφ.1.comp (continuous_const_mul h))).aestronglyMeasurable
      (.of_forall fun g => by simpa [norm_detInv] using hC (h * g))
  have op : ∀ δ : ratU σ Y.J, ∀ x, T (Quotient.mk _ (ratE he δ)) x = k (h⁻¹ * (δ • x)) := fun δ x => by
    simp only [k, T, hf.out hχ, ratE, Subgroup.smul_def, smul_eq_mul]
    rw [← Law.diag' hf d0 he h (e (1, h⁻¹ * _)), ← map_mul, ← map_mul, detInv_mul, detInv_mul, detInv_rat hχ δ.2, mul_inv_cancel_left,
      hφ.2.1 _ δ.2]
    have : detInv χ h * detInv χ h⁻¹ = 1 := by rw [← detInv_mul, mul_inv_cancel, detInv_rat hχ (one_mem _)]
    simp only [Prod.mk_mul_mk, one_mul, mul_one, mul_inv_cancel_left]
    linear_combination (-(f (e (h, δ * x)) * detInv χ x * φ x)) * this
  have sb : ∀ (p : Cos σ Y → Prop) [DecidablePred p], Summable fun q => if p q then ∫ x in D, T q x ∂μ else 0 := fun p _ =>
    Summable.of_norm_bounded sa.norm fun q => by split_ifs; exacts [le_rfl, by simp]
  calc _ = ∫ x in D, ∑' q, T q x ∂μ := integral_congr_ae (.of_forall fun x => (((hs _).mul_right _).mul_right _).tsum_eq.symm)
    _ = ∑' q, ∫ x in D, T q x ∂μ := integral_tsum (fun q => (cT q).aestronglyMeasurable) hfin
    _ = ∑' q, ((if Neg e q then ∫ x in D, T q x ∂μ else 0) + if ¬ Neg e q then ∫ x in D, T q x ∂μ else 0) :=
        tsum_congr fun q => by by_cases hq : Neg e q <;> simp [hq]
    _ = ∑' q, if ¬ Neg e q then ∫ x in D, T q x ∂μ else 0 := by
        rw [(sb (Neg e)).tsum_add (sb fun q => ¬ Neg e q), add_eq_right]
        refine Eq.trans ?_ neg
        exact tsum_congr fun q => by by_cases hq : Neg e q <;> simp [hq]
    _ = ∑' δ : ratU σ Y.J, ∫ x in D, k (h⁻¹ * (δ • x)) ∂μ := by
        rw [← (ratE_inj he).tsum_eq]
        · exact tsum_congr fun δ => by rw [if_pos (by rw [neg_iff he, not_not]; exact ⟨δ, rfl⟩)]; simp only [op]
        · intro q hq
          by_contra hn
          exact hq (if_neg (not_not.2 ((neg_iff he q).2 hn)))
    _ = _ := by
        rw [← hD.integral_eq_tsum'' (fun x => k (h⁻¹ * x)) (ik.comp_mul_left h⁻¹), integral_mul_left_eq_self k]
end GlobalTheory.ThK.Dbl
