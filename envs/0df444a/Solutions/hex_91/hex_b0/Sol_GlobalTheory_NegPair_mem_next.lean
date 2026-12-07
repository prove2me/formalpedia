-- Prove2me | solution 1 for GlobalTheory.NegPair.mem_next
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T00:09:26.193941+00:00
-- url     : https://prove2.me/submissions/510b7d6e-cc99-4da8-a836-57ae395e4f10

import Mathlib
import Definitions.hex_d5.hex_09.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NodeAgree
import Definitions.hex_c8.hex_01.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NormalFam
import Definitions.hex_0a.hex_e4.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksLemmas
import Definitions.hex_62.hex_a6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_AdmissibleDiscreteSeriesOfHasParam
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_9d.hex_eb.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DiscreteSeriesUpqExistsIffDsExists_9f0bd1a8d54ec461
import Definitions.hex_d7.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsUniformRealThetaIntertwinerChainStep
import Definitions.hex_72.hex_40.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsItWOfGlobIt
import Definitions.hex_f0.hex_15.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CartFrSgn
import Definitions.hex_4d.hex_33.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RealThetaIntertwinerAdjointIsRealThetaIntertwine
import Definitions.hex_32.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasInfExpIffHasInfQ
import Definitions.hex_39.hex_60.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GridColumnParametersNegatedDataARPair
import Theorems.hex_15.hex_b5.Thm_GlobalTheory_NegPair_sLen_ge
import Theorems.hex_06.hex_bc.Thm_GlobalTheory_NegPair_gapQ
import Theorems.hex_05.hex_24.Thm_GlobalTheory_NegPair_a_le_a
import Theorems.hex_67.hex_60.Thm_GlobalTheory_NegPair_cloudHalf_lt
import Theorems.hex_2e.hex_11.Thm_GlobalTheory_NegPair_block_sym
import Theorems.hex_c3.hex_87.Thm_P2M_GlobalTheory_NegPair_blockC__le_6308393fd668
import Theorems.hex_76.hex_d6.Thm_GlobalTheory_NegPair_cen_bounds
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_de.hex_5c.Thm_GlobalTheory_AdelicU_heightGL_one
import Theorems.hex_6d.hex_40.Thm_GlobalTheory_AdelicU_infEmb_tmul
import Theorems.hex_6c.hex_f3.Thm_GlobalTheory_Capelli_polar_apply
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_ec.hex_f6.Thm_GlobalTheory_FockSeq_diag_apply
import Theorems.hex_a1.hex_00.Thm_GlobalTheory_Grow_IsQuotIntL1_left
import Theorems.hex_83.hex_27.Thm_GlobalTheory_Grow_RapidDec_left
import Theorems.hex_56.hex_cd.Thm_GlobalTheory_HermitianGauss_mem_pts
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_42.hex_35.Thm_GlobalTheory_IntegralAgainstMeasure_integralAgainstLinear_apply
import Theorems.hex_47.hex_11.Thm_GlobalTheory_IntegralAgainstMeasure_integralAgainst_apply
import Theorems.hex_92.hex_9d.Thm_GlobalTheory_IsLatticeEmb_extend_apply
import Theorems.hex_f8.hex_ef.Thm_GlobalTheory_JointHarm_length_negList
import Theorems.hex_aa.hex_08.Thm_GlobalTheory_JointHarm_length_posList
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_59.hex_ff.Thm_GlobalTheory_SignedHC_GridData_mem_parPi
import Theorems.hex_31.hex_92.Thm_GlobalTheory_SkewModel_hypForm_apply
import Theorems.hex_47.hex_1a.Thm_GlobalTheory_SphJet_formOf_apply
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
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
import Theorems.hex_35.hex_d3.Thm_P2M_GlobalTheory_Grow_ModGrowth__left_ad4ff7802fa8
import Theorems.hex_57.hex_6e.Thm_P2M_GlobalTheory_Grow_ModGrowth__right_4ead7db9ff11
import Theorems.hex_09.hex_27.Thm_P2M_GlobalTheory_JointHarm_Minor_what__15a22b439849
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9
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
import Theorems.hex_b4.hex_05.Thm_ReciprocityTheory_ChartRestriction_G_I2_actE_apply
import Theorems.hex_c0.hex_69.Thm_ReciprocityTheory_MultiplicativeHeights_SemiDegIdx_consZero_succ
import Theorems.hex_18.hex_09.Thm_ReciprocityTheory_MultiplicativeHeights_SemiDegIdx_consZero_zero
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
attribute [local simp] GlobalTheory.AdelicU.infEmb_tmul
attribute [local simp] GlobalTheory.Capelli.polar_apply
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.FockSeq.diag_apply
attribute [local simp] GlobalTheory.HermitianGauss.mem_pts
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.IntegralAgainstMeasure.integralAgainstLinear_apply
attribute [local simp] GlobalTheory.IntegralAgainstMeasure.integralAgainst_apply
attribute [local simp] GlobalTheory.IsLatticeEmb.extend_apply
attribute [local simp] GlobalTheory.JointHarm.length_negList
attribute [local simp] GlobalTheory.JointHarm.length_posList
attribute [local simp] GlobalTheory.LocalLattice.hermPairing_apply
attribute [local simp] GlobalTheory.SkewModel.hypForm_apply
attribute [local simp] GlobalTheory.SphJet.formOf_apply
attribute [local simp] GlobalTheory.orthogonalQuotientForm_mk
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
attribute [local simp] ReciprocityTheory.ChartRestriction.G.I2.actE_apply
attribute [local simp] ReciprocityTheory.MultiplicativeHeights.SemiDegIdx.consZero_succ
attribute [local simp] ReciprocityTheory.MultiplicativeHeights.SemiDegIdx.consZero_zero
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open GlobalTheory.Grid GlobalTheory.ChiGrid GlobalTheory.GridJoin
open scoped Pointwise TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Chain GlobalTheory.ChainFr GlobalTheory.Chain.RealIt GlobalTheory.PairLift
noncomputable section
open GlobalTheory GlobalTheory.NegPair
open GlobalTheory.Grid
namespace GlobalTheory.NegPair
theorem _root_.solution (D : D7) (τ : D.what₂.Tau) {i : ℕ} (hi : i < D.R.m) (x : ℚ) (b : Bool) :
    (x, b) ∈ (GlobalTheory.Grid.grid D τ).parPi (i + 1) ↔
      (b = true ∧ (((x, true) ∈ (GlobalTheory.Grid.grid D τ).parPi i ∧ x < ((GlobalTheory.Grid.cen D τ (D.R.m - i) : ℤ) : ℚ)) ∨
        ((GlobalTheory.Grid.cen D τ (D.R.m - i) : ℤ) : ℚ) - x ∈ block (GlobalTheory.Grid.sLen D - 1) ∨
        (x, false) ∈ (GlobalTheory.Grid.grid D τ).parPi i)) ∨
      (b = false ∧ (x, true) ∈ (GlobalTheory.Grid.grid D τ).parPi i ∧ ((GlobalTheory.Grid.cen D τ (D.R.m - i) : ℤ) : ℚ) < x) := by
  have hg := gapQ D
  have hs : (6 : ℚ) ≤ GlobalTheory.Grid.sLen D := by exact_mod_cast sLen_ge D
  have hN : (0 : ℚ) ≤ (GlobalTheory.Grid.bigN D : ℚ) ^ 3 := by positivity
  obtain ⟨hcl, hcu, hj1⟩ := cen_bounds D τ hi
  have hm : (GlobalTheory.Grid.grid D τ).m = D.R.m := rfl
  have e1 : D.R.m - (i + 1) = D.R.m - i - 1 := by omega
  have e2 : D.R.m - (i + 1) + 1 = D.R.m - i := by omega

  have below : ∀ l, (GlobalTheory.Grid.grid D τ).a l < ((GlobalTheory.Grid.cen D τ (D.R.m - i) : ℤ) : ℚ) → D.R.m - i ≤ l := by
    intro l hl
    by_contra h
    have := a_le_a D τ (show l ≤ D.R.m - i - 1 by omega)
    linarith
  have above : ∀ l, ((GlobalTheory.Grid.cen D τ (D.R.m - i) : ℤ) : ℚ) < (GlobalTheory.Grid.grid D τ).a l → l < D.R.m - i := by
    intro l hl
    by_contra h
    have := a_le_a D τ (show D.R.m - i ≤ l by omega)
    linarith
  have lowj : ∀ y, y ≤ (GlobalTheory.Grid.grid D τ).a (D.R.m - i) → y < ((GlobalTheory.Grid.cen D τ (D.R.m - i) : ℤ) : ℚ) := by
    intro y hy; linarith
  have cl : ∀ y ∈ (GlobalTheory.Grid.grid D τ).cloudHalf, y ≤ (GlobalTheory.Grid.grid D τ).a (D.R.m - i) := by
    intro y hy
    have h1 := cloudHalf_lt D τ hy
    have h3 := a_le_a D τ (show D.R.m - i ≤ D.R.m by omega)
    have : (0 : ℚ) ≤ GlobalTheory.Grid.gap D := Nat.cast_nonneg _
    linarith
  constructor
  · intro h
    rcases GlobalTheory.SignedHC.GridData.mem_parPi.1 h with ⟨l, hl, he⟩ | ⟨hc, h2⟩ | ⟨l, hl1, hl2, hb, h2⟩
    · simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      rw [hm] at hl ⊢
      rw [e1]
      by_cases hlj : D.R.m - i ≤ l
      · left
        refine ⟨by simp; omega, Or.inl ⟨GlobalTheory.SignedHC.GridData.mem_parPi.2 (Or.inl ⟨l, hl, ?_⟩), lowj _ (a_le_a D τ hlj)⟩⟩
        simp [hm, hlj]
      · by_cases hl1 : l = D.R.m - i - 1
        · subst hl1
          left
          refine ⟨by simp, Or.inr (Or.inr (GlobalTheory.SignedHC.GridData.mem_parPi.2 (Or.inl ⟨_, hl, ?_⟩)))⟩
          have : D.R.m - i - (D.R.m - i - 1) = 1 := by omega
          simp [hm, hlj, this]
        · have hpar : D.R.m - i - l = (D.R.m - i - 1 - l) + 1 := by omega
          by_cases hev : Even (D.R.m - i - 1 - l)
          · left
            refine ⟨by simp [hev], Or.inr (Or.inr (GlobalTheory.SignedHC.GridData.mem_parPi.2 (Or.inl ⟨l, hl, ?_⟩)))⟩
            simp [hm, hlj, hpar, Nat.even_add_one, hev]
          · right
            refine ⟨by simp [hev]; omega, GlobalTheory.SignedHC.GridData.mem_parPi.2 (Or.inl ⟨l, hl, ?_⟩), ?_⟩
            · simp [hm, hlj, hpar, Nat.even_add_one, hev]
            · have := a_le_a D τ (show l ≤ D.R.m - i - 1 by omega)
              linarith
    · obtain ⟨x, b⟩ := (⟨x, b⟩ : ℚ × Bool)
      simp only at hc h2
      subst h2
      left
      exact ⟨rfl, Or.inl ⟨GlobalTheory.SignedHC.GridData.mem_parPi.2 (Or.inr (Or.inl ⟨hc, rfl⟩)), lowj _ (cl _ hc)⟩⟩
    · simp only at hb h2
      subst h2
      rw [hm, e2] at hl1
      rw [hm] at hl2
      left
      refine ⟨rfl, ?_⟩
      rcases eq_or_lt_of_le hl1 with h | h
      · subst h
        exact Or.inr (Or.inl (block_sym.2 hb))
      · refine Or.inl ⟨GlobalTheory.SignedHC.GridData.mem_parPi.2 (Or.inr (Or.inr ⟨l, by rw [hm]; omega, by rw [hm]; exact hl2, hb, rfl⟩)), ?_⟩
        exact lowj _ (blockC'_le D τ (by omega) hl2 hb)
  · rintro (⟨rfl, (⟨h, hx⟩ | h | h)⟩ | ⟨rfl, h, hx⟩)
    · rcases GlobalTheory.SignedHC.GridData.mem_parPi.1 h with ⟨l, hl, he⟩ | ⟨hc, _⟩ | ⟨l, hl1, hl2, hb, _⟩
      · simp only [Prod.mk.injEq] at he
        obtain ⟨rfl, -⟩ := he
        have := below l hx
        exact GlobalTheory.SignedHC.GridData.mem_parPi.2 (Or.inl ⟨l, hl, by rw [hm] at hl ⊢; simp; omega⟩)
      · exact GlobalTheory.SignedHC.GridData.mem_parPi.2 (Or.inr (Or.inl ⟨hc, rfl⟩))
      · rw [hm] at hl1 hl2
        exact GlobalTheory.SignedHC.GridData.mem_parPi.2 (Or.inr (Or.inr ⟨l, by rw [hm]; omega, by rw [hm]; exact hl2, hb, rfl⟩))
    · exact GlobalTheory.SignedHC.GridData.mem_parPi.2 (Or.inr (Or.inr ⟨D.R.m - i, by rw [hm]; omega, by rw [hm]; omega,
        block_sym.1 h, rfl⟩))
    · rcases GlobalTheory.SignedHC.GridData.mem_parPi.1 h with ⟨l, hl, he⟩ | ⟨hc, h2⟩ | ⟨l, hl1, hl2, hb, h2⟩
      · simp only [Prod.mk.injEq] at he
        obtain ⟨rfl, he⟩ := he
        rw [hm] at hl he
        have h1 : ¬ (D.R.m - i ≤ l) := by intro h'; simp [h'] at he
        have h2 : ¬ Even (D.R.m - i - l) := by intro h'; simp [h'] at he
        refine GlobalTheory.SignedHC.GridData.mem_parPi.2 (Or.inl ⟨l, hl, ?_⟩)
        rw [hm, e1]
        by_cases hl1 : l = D.R.m - i - 1
        · simp [hl1]
        · have hpar : D.R.m - i - l = (D.R.m - i - 1 - l) + 1 := by omega
          rw [hpar, Nat.even_add_one, not_not] at h2
          simp [h2]
      · simp at h2
      · simp at h2
    · rcases GlobalTheory.SignedHC.GridData.mem_parPi.1 h with ⟨l, hl, he⟩ | ⟨hc, h2⟩ | ⟨l, hl1, hl2, hb, h2⟩
      · simp only [Prod.mk.injEq] at he
        obtain ⟨rfl, he⟩ := he
        rw [hm] at hl he
        have hl' := above l hx
        have h1 : ¬ (D.R.m - i ≤ l) := by omega
        have h2 : Even (D.R.m - i - l) := by
          by_contra h'; simp [h1, h'] at he
        refine GlobalTheory.SignedHC.GridData.mem_parPi.2 (Or.inl ⟨l, hl, ?_⟩)
        rw [hm, e1]
        have hl1 : ¬ (D.R.m - i - 1 ≤ l) := by
          intro h'
          have : D.R.m - i - l = 1 := by omega
          rw [this] at h2; exact absurd h2 (by decide)
        have hpar : D.R.m - i - l = (D.R.m - i - 1 - l) + 1 := by omega
        rw [hpar, Nat.even_add_one] at h2
        simp [hl1, h2]
      · exfalso; have := lowj _ (cl _ hc); linarith
      · rw [hm] at hl1 hl2
        exfalso; have := lowj _ (blockC'_le D τ (by omega) hl2 hb); linarith
end GlobalTheory.NegPair
