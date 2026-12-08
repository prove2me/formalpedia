-- Prove2me | solution 1 for GlobalTheory.Unf.MajInt.maj_integrable
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-08T02:16:33.055025+00:00
-- url     : https://prove2.me/submissions/68dc37fc-0777-4e04-a6a4-d24c003f3355

import Mathlib
import Definitions.hex_7b.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsQuasiFam
import Definitions.hex_fc.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_RealSizeNonneg
import Definitions.hex_0e.hex_1e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_UnifModGrowthOfIsUnifModerate
import Definitions.hex_aa.hex_01.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ThetaAbsoluteSum
import Definitions.hex_e4.hex_33.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_TransvectionAction
import Definitions.hex_25.hex_92.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_WeilDatumExistence
import Definitions.hex_9b.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_AdelicMatrixSchwartzMajorantMeasurableRationalShStatement
import Definitions.hex_30.hex_87.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_InfFam
import Definitions.hex_85.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IntegrableMajorantCoordinateCosetMeasure
import Theorems.hex_bb.hex_83.Thm_GlobalTheory_Unf_MajInt_compAt_shift
import Theorems.hex_cf.hex_52.Thm_GlobalTheory_Unf_MajInt_finPart_shift
import Theorems.hex_f3.hex_7b.Thm_GlobalTheory_Unf_MajInt_shift_off
import Theorems.hex_60.hex_fe.Thm_GlobalTheory_Unf_MajInt_norm_compAt_le
import Theorems.hex_c4.hex_e8.Thm_GlobalTheory_Unf_MajInt_real_ineq
import Theorems.hex_70.hex_80.Thm_GlobalTheory_Unf_MajInt_summable_nine_pow_mul_inv_sq_succ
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
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_c2.hex_cf.Thm_Formalism_MainNotions_G_KapIDef_mem_Icc
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_de.hex_5c.Thm_GlobalTheory_AdelicU_heightGL_one
import Theorems.hex_f1.hex_3d.Thm_GlobalTheory_AdelicU_height_one
import Theorems.hex_6d.hex_40.Thm_GlobalTheory_AdelicU_infEmb_tmul
import Theorems.hex_52.hex_c9.Thm_GlobalTheory_CMVal_coe_latticeSub
import Theorems.hex_a0.hex_75.Thm_GlobalTheory_CuspDecay_measure_lt_top
import Theorems.hex_5f.hex_2f.Thm_GlobalTheory_Doubling_flatSec_self
import Theorems.hex_c7.hex_f3.Thm_GlobalTheory_Doubling_unitFin_ideleAtInf
import Theorems.hex_b6.hex_ae.Thm_GlobalTheory_Doubling_unitFin_ideleAt_self
import Theorems.hex_34.hex_4b.Thm_GlobalTheory_Doubling_unitInf_ideleAt
import Theorems.hex_f3.hex_2d.Thm_GlobalTheory_Doubling_unitInf_ideleAtInf_self
import Theorems.hex_2e.hex_f6.Thm_GlobalTheory_Doubling_val_aOf
import Theorems.hex_a2.hex_23.Thm_GlobalTheory_Doubling_val_leviOf
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_ba.hex_76.Thm_GlobalTheory_IndefiniteRowSideFullHecke_WordMatrixSeminorms_ThetaGrowth_at
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_ac.hex_95.Thm_GlobalTheory_MixModel_adj_add
import Theorems.hex_1d.hex_dc.Thm_GlobalTheory_MixModel_adj_adj
import Theorems.hex_5d.hex_53.Thm_GlobalTheory_MixModel_adj_gA
import Theorems.hex_e9.hex_bf.Thm_GlobalTheory_MixModel_adj_giA
import Theorems.hex_b8.hex_de.Thm_GlobalTheory_MixModel_adj_mul
import Theorems.hex_40.hex_21.Thm_GlobalTheory_MixModel_adj_neg
import Theorems.hex_53.hex_12.Thm_GlobalTheory_MixModel_adj_one
import Theorems.hex_1a.hex_7c.Thm_GlobalTheory_MixModel_adj_smul
import Theorems.hex_0a.hex_81.Thm_GlobalTheory_MixModel_adj_sub
import Theorems.hex_e5.hex_6f.Thm_GlobalTheory_MixModel_adj_zero
import Theorems.hex_e2.hex_a5.Thm_GlobalTheory_MixModel_cA_half
import Theorems.hex_12.hex_a4.Thm_GlobalTheory_MixModel_gA_giA_cancel
import Theorems.hex_c9.hex_88.Thm_GlobalTheory_MixModel_gA_mul_giA
import Theorems.hex_28.hex_a9.Thm_GlobalTheory_MixModel_giA_gA_cancel
import Theorems.hex_dc.hex_7f.Thm_GlobalTheory_MixModel_mt_ofMat
import Theorems.hex_ff.hex_02.Thm_GlobalTheory_MixModel_mt_one
import Theorems.hex_b0.hex_59.Thm_GlobalTheory_MixModel_rat_add
import Theorems.hex_94.hex_98.Thm_GlobalTheory_MixModel_rat_neg
import Theorems.hex_cb.hex_7b.Thm_GlobalTheory_MixModel_rat_smul
import Theorems.hex_8d.hex_04.Thm_GlobalTheory_MixModel_rat_sub
import Theorems.hex_41.hex_af.Thm_GlobalTheory_MixModel_rat_zero
import Theorems.hex_f9.hex_06.Thm_GlobalTheory_NormSum_Pair_norm_nonneg
import Theorems.hex_c8.hex_46.Thm_GlobalTheory_T_adelicMatrixSchwartzMajorant_measurable_rationalShift
import Theorems.hex_93.hex_2e.Thm_GlobalTheory_Unf_maj_nonneg
import Theorems.hex_ce.hex_25.Thm_GlobalTheory_Unf_realSize_nonneg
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
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_ae.hex_aa.Thm_ReciprocityTheory_L2DbarEstimates_CkR_ofReal
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr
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
attribute [local simp] Formalism.L2.Host.Frame.iso_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.AdelicU.heightGL_one
attribute [local simp] GlobalTheory.AdelicU.height_one
attribute [local simp] GlobalTheory.AdelicU.infEmb_tmul
attribute [local simp] GlobalTheory.CMVal.coe_latticeSub
attribute [local simp] GlobalTheory.Doubling.flatSec_self
attribute [local simp] GlobalTheory.Doubling.unitFin_ideleAtInf
attribute [local simp] GlobalTheory.Doubling.unitFin_ideleAt_self
attribute [local simp] GlobalTheory.Doubling.unitInf_ideleAt
attribute [local simp] GlobalTheory.Doubling.unitInf_ideleAtInf_self
attribute [local simp] GlobalTheory.Doubling.val_aOf
attribute [local simp] GlobalTheory.Doubling.val_leviOf
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.LocalLattice.hermPairing_apply
attribute [local simp] GlobalTheory.MixModel.adj_add
attribute [local simp] GlobalTheory.MixModel.adj_adj
attribute [local simp] GlobalTheory.MixModel.adj_gA
attribute [local simp] GlobalTheory.MixModel.adj_giA
attribute [local simp] GlobalTheory.MixModel.adj_mul
attribute [local simp] GlobalTheory.MixModel.adj_neg
attribute [local simp] GlobalTheory.MixModel.adj_one
attribute [local simp] GlobalTheory.MixModel.adj_smul
attribute [local simp] GlobalTheory.MixModel.adj_sub
attribute [local simp] GlobalTheory.MixModel.adj_zero
attribute [local simp] GlobalTheory.MixModel.cA_half
attribute [local simp] GlobalTheory.MixModel.gA_giA_cancel
attribute [local simp] GlobalTheory.MixModel.gA_mul_giA
attribute [local simp] GlobalTheory.MixModel.giA_gA_cancel
attribute [local simp] GlobalTheory.MixModel.mt_ofMat
attribute [local simp] GlobalTheory.MixModel.mt_one
attribute [local simp] GlobalTheory.MixModel.rat_add
attribute [local simp] GlobalTheory.MixModel.rat_neg
attribute [local simp] GlobalTheory.MixModel.rat_smul
attribute [local simp] GlobalTheory.MixModel.rat_sub
attribute [local simp] GlobalTheory.MixModel.rat_zero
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Unf
open scoped ComplexOrder ENNReal NNReal ContDiff
set_option synthInstance.maxHeartbeats 160000
open GlobalTheory GlobalTheory.Unf GlobalTheory.Unf.MajInt
namespace GlobalTheory.Unf.MajInt
theorem _root_.solution : ∀ (D : D7) (θ : InfFam D), IsInfFam θ → ∀ (m n : ℕ) (P : Fin m → Fin n → Prop)
    (a : Mx D m n) (μ : Measure (Mx D m n)), IsFiniteMeasureOnCompacts μ →
    (∀ᵐ x ∂μ, ∀ i j, ¬ P i j → x i j = a i j) →
    (∀ t : Mx D m n, (∀ i j, ¬ P i j → t i j = 0) → Measure.map (fun x => x + t) μ = μ) →
    ∃ N : ℕ, ∀ K : Set (Mx D m n), IsCompact K → Integrable (maj θ K N) μ := by
  intro D θ hθ m n P a μ hμ hae hinv
  classical
  set d := Fintype.card D.what₂.Tau * (m * n) with hd
  refine ⟨2 * d + 2, fun K hK => ?_⟩
  obtain ⟨hcl, hcont, hmeas, hcpt⟩ := (GlobalTheory.T.adelicMatrixSchwartzMajorant_measurable_rationalShift D θ hθ).1 m n K hK
  haveI : BorelSpace (Mx D m n) := ⟨rfl⟩
  set M : ℝ := realSize θ a + 2 * d with hM
  set Q := {x : Mx D m n | InBox K x ∧ realSize θ x ≤ M} with hQdef
  have hQ : μ Q < (⊤ : ℝ≥0∞) := (hcpt M).measure_lt_top
  let box : ℕ → Finset (D.what₂.Tau × Fin m × Fin n → ℤ × ℤ) := fun L =>
    Fintype.piFinset fun _ => Finset.Icc (-(L : ℤ)) L ×ˢ Finset.Icc (-(L : ℤ)) L
  have hcard : ∀ L : ℕ, (box L).card = ((2 * L + 1) ^ 2) ^ d := by
    intro L
    simp only [box, Fintype.card_piFinset, Finset.card_product, Int.card_Icc, Finset.prod_const, Finset.card_univ,
      Fintype.card_prod, Fintype.card_fin, hd]
    have : (↑L + 1 - -(L : ℤ)).toNat = 2 * L + 1 := by omega
    rw [this, sq]
  have htr : ∀ z, μ ((fun x => x - shift P z) ⁻¹' Q) ≤ μ Q := by
    intro z
    have hoff : ∀ i j, ¬ P i j → (-shift (D := D) P z) i j = 0 := by
      intro i j h; rw [Matrix.neg_apply, shift_off P z i j h, neg_zero]
    have hm : Measurable (fun x : Mx D m n => x + -shift P z) := (continuous_add_right _).measurable
    calc μ ((fun x => x - shift P z) ⁻¹' Q) = μ ((fun x => x + -shift P z) ⁻¹' Q) := by
          simp only [sub_eq_add_neg]
      _ ≤ μ.map (fun x => x + -shift P z) Q := Measure.le_map_apply hm.aemeasurable Q
      _ = μ Q := by rw [hinv _ hoff]
  have hcov : ∀ L : ℕ, ∀ x : Mx D m n, (∀ i j, ¬ P i j → x i j = a i j) → InBox K x → realSize θ x ≤ L →
      ∃ z ∈ box L, x - shift P z ∈ Q := by
    intro L x hx hb hL
    let z : D.what₂.Tau × Fin m × Fin n → ℤ × ℤ := fun p =>
      (⌊(compAt θ p.1 x p.2.1 p.2.2).re⌋, ⌊(compAt θ p.1 x p.2.1 p.2.2).im⌋)
    have key : ∀ r : ℝ, |r| ≤ L → -(L : ℤ) ≤ ⌊r⌋ ∧ ⌊r⌋ ≤ L := by
      intro r hr
      rw [abs_le] at hr
      constructor
      · apply Int.le_floor.2; push_cast; linarith
      · have := Int.floor_le r
        exact_mod_cast (show (⌊r⌋ : ℝ) ≤ L by linarith)
    refine ⟨z, ?_, ?_, ?_⟩
    · simp only [box, Fintype.mem_piFinset, Finset.mem_product, Finset.mem_Icc]
      intro p
      have h1 := norm_compAt_le θ x p.1 p.2.1 p.2.2
      have hre := Complex.abs_re_le_norm (compAt θ p.1 x p.2.1 p.2.2)
      have him := Complex.abs_im_le_norm (compAt θ p.1 x p.2.1 p.2.2)
      exact ⟨key _ (by linarith), key _ (by linarith)⟩
    · obtain ⟨k, hk, hk0⟩ := hb
      refine ⟨k, hk, ?_⟩
      ext i j
      have h1 := congrFun (congrFun hk0 i) j
      have h2 := finPart_shift (D := D) P z i j
      simp only [Matrix.map_apply, Matrix.sub_apply, Matrix.zero_apply, map_sub] at h1 ⊢
      rw [h2]; linear_combination h1
    · show realSize θ (x - shift P z) ≤ M
      have hterm : ∀ τ i j, ‖compAt θ τ (x - shift P z) i j‖ ≤ ‖compAt θ τ a i j‖ + 2 := by
        intro τ i j
        have e : compAt θ τ (x - shift P z) i j = compAt θ τ x i j - compAt θ τ (shift P z) i j := by
          simp only [compAt, Matrix.map_apply, Matrix.sub_apply, map_sub]
        rw [e, compAt_shift hθ]
        by_cases hP : P i j
        · rw [if_pos hP]
          refine le_trans ?_ (le_add_of_nonneg_left (norm_nonneg _))
          refine le_trans (Complex.norm_le_abs_re_add_abs_im _) ?_
          set c := compAt θ τ x i j
          have hre : (c - ((⌊c.re⌋ : ℤ) + (⌊c.im⌋ : ℤ) * Complex.I)).re = c.re - ⌊c.re⌋ := by simp
          have him : (c - ((⌊c.re⌋ : ℤ) + (⌊c.im⌋ : ℤ) * Complex.I)).im = c.im - ⌊c.im⌋ := by simp
          show |(c - ((⌊c.re⌋ : ℤ) + (⌊c.im⌋ : ℤ) * Complex.I)).re| +
            |(c - ((⌊c.re⌋ : ℤ) + (⌊c.im⌋ : ℤ) * Complex.I)).im| ≤ 2
          rw [hre, him]
          have a1 := Int.floor_le c.re
          have a2 := Int.lt_floor_add_one c.re
          have a3 := Int.floor_le c.im
          have a4 := Int.lt_floor_add_one c.im
          rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ c.re - ⌊c.re⌋),
            abs_of_nonneg (by linarith : (0 : ℝ) ≤ c.im - ⌊c.im⌋)]
          linarith
        · rw [if_neg hP, sub_zero]
          have : compAt θ τ x i j = compAt θ τ a i j := by
            simp only [compAt, Matrix.map_apply, hx i j hP]
          rw [this]; linarith
      unfold realSize
      calc ∑ τ, ∑ i, ∑ j, ‖compAt θ τ (x - shift P z) i j‖ ≤ ∑ τ, ∑ i, ∑ j, (‖compAt θ τ a i j‖ + 2) :=
            Finset.sum_le_sum fun τ _ => Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hterm τ i j
        _ = M := by
            simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              hM, hd, realSize]
            push_cast; ring
  have hS : ∀ L : ℕ, μ {x | InBox K x ∧ realSize θ x ≤ L} ≤ (box L).card * μ Q := by
    intro L
    calc μ {x | InBox K x ∧ realSize θ x ≤ L} ≤ μ (⋃ z ∈ box L, (fun x => x - shift P z) ⁻¹' Q) := by
          refine measure_mono_ae ?_
          filter_upwards [hae] with x hx
          intro hxS
          obtain ⟨z, hz, hq⟩ := hcov L x hx hxS.1 hxS.2
          exact Set.mem_biUnion hz hq
      _ ≤ ∑ z ∈ box L, μ ((fun x => x - shift P z) ⁻¹' Q) := measure_biUnion_finset_le _ _
      _ ≤ ∑ z ∈ box L, μ Q := Finset.sum_le_sum fun z _ => htr z
      _ = (box L).card * μ Q := by rw [Finset.sum_const, nsmul_eq_mul]
  have hSm : ∀ R : ℕ, MeasurableSet {x : Mx D m n | InBox K x ∧ realSize θ x ≤ ((R + 1 : ℕ) : ℝ)} := fun R =>
    (hcl.inter (isClosed_le hcont continuous_const)).measurableSet
  have hmaj : ∀ x, ENNReal.ofReal (maj θ K (2 * d + 2) x) ≤ ∑' R : ℕ,
      {x : Mx D m n | InBox K x ∧ realSize θ x ≤ ((R + 1 : ℕ) : ℝ)}.indicator
        (fun _ => ENNReal.ofReal (((1 + (R : ℝ)) ^ (2 * d + 2))⁻¹)) x := by
    intro x
    by_cases hb : InBox K x
    · have hx0 := realSize_nonneg θ x
      refine le_trans ?_ (ENNReal.le_tsum ⌊realSize θ x⌋₊)
      have hmem : InBox K x ∧ realSize θ x ≤ ((⌊realSize θ x⌋₊ + 1 : ℕ) : ℝ) :=
        ⟨hb, by push_cast; exact (Nat.lt_floor_add_one _).le⟩
      simp only [Set.indicator, Set.mem_setOf_eq]
      rw [if_pos hmem]
      unfold maj; rw [if_pos hb]
      apply ENNReal.ofReal_le_ofReal
      apply inv_anti₀ (by positivity)
      apply pow_le_pow_left₀ (by positivity)
      linarith [Nat.floor_le hx0]
    · unfold maj; rw [if_neg hb, ENNReal.ofReal_zero]; exact bot_le
  refine ⟨(hmeas _).aestronglyMeasurable, ?_⟩
  unfold HasFiniteIntegral
  have henorm : ∀ x, ‖maj θ K (2 * d + 2) x‖ₑ = ENNReal.ofReal (maj θ K (2 * d + 2) x) := fun x => by
    rw [← ofReal_norm_eq_enorm, Real.norm_of_nonneg (maj_nonneg _ _ _ _)]
  simp_rw [henorm]
  calc ∫⁻ x, ENNReal.ofReal (maj θ K (2 * d + 2) x) ∂μ
      ≤ ∫⁻ x, ∑' R : ℕ, {x : Mx D m n | InBox K x ∧ realSize θ x ≤ ((R + 1 : ℕ) : ℝ)}.indicator
        (fun _ => ENNReal.ofReal (((1 + (R : ℝ)) ^ (2 * d + 2))⁻¹)) x ∂μ := lintegral_mono hmaj
    _ = ∑' R : ℕ, ENNReal.ofReal (((1 + (R : ℝ)) ^ (2 * d + 2))⁻¹) *
          μ {x : Mx D m n | InBox K x ∧ realSize θ x ≤ ((R + 1 : ℕ) : ℝ)} := by
        rw [lintegral_tsum (fun R => (measurable_const.indicator (hSm R)).aemeasurable)]
        congr 1; funext R; exact lintegral_indicator_const (hSm R) _
    _ ≤ ∑' R : ℕ, ENNReal.ofReal (9 ^ d * ((((R : ℝ) + 1) ^ 2)⁻¹)) * μ Q := by
        refine ENNReal.tsum_le_tsum fun R => ?_
        calc ENNReal.ofReal (((1 + (R : ℝ)) ^ (2 * d + 2))⁻¹) *
              μ {x : Mx D m n | InBox K x ∧ realSize θ x ≤ ((R + 1 : ℕ) : ℝ)}
            ≤ ENNReal.ofReal (((1 + (R : ℝ)) ^ (2 * d + 2))⁻¹) * ((box (R + 1)).card * μ Q) := by
              gcongr; exact hS (R + 1)
          _ = ENNReal.ofReal (((1 + (R : ℝ)) ^ (2 * d + 2))⁻¹ * ((((2 * (R + 1) + 1) ^ 2) ^ d : ℕ) : ℝ)) * μ Q := by
              rw [hcard, ← mul_assoc, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
          _ ≤ ENNReal.ofReal (9 ^ d * ((((R : ℝ) + 1) ^ 2)⁻¹)) * μ Q := by
              exact mul_le_mul' (ENNReal.ofReal_le_ofReal (real_ineq d R)) le_rfl
    _ = ENNReal.ofReal (∑' R : ℕ, 9 ^ d * ((((R : ℝ) + 1) ^ 2)⁻¹)) * μ Q := by
        rw [ENNReal.tsum_mul_right, ENNReal.ofReal_tsum_of_nonneg (fun R => by positivity) (summable_nine_pow_mul_inv_sq_succ d)]
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hQ
end GlobalTheory.Unf.MajInt
