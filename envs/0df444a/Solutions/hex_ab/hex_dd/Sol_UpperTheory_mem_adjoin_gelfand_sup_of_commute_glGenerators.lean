-- Prove2me | solution 1 for UpperTheory.mem_adjoin_gelfand_sup_of_commute_glGenerators
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-05T17:47:11.746965+00:00
-- url     : https://prove2.me/submissions/2e9541ae-b4b6-4bd7-9b72-100d387ce622

import Mathlib
import Definitions.hex_54.hex_df.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSquareIntegrableIffMemL2
import Definitions.hex_93.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DifferentiableOfIsSm
import Definitions.hex_96.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemNilRad
import Definitions.hex_03.hex_15.Def_Formalism_RealPlaceAnalysis_ThirdArithmeticHolds
import Definitions.hex_0a.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_PolarConjTranspose
import Definitions.hex_b5.hex_14.Def_Development_AutomorphicArithmetic_DivisorFrames_MemAdjoinGelfandSupOfCommuteGlGenerators
import Theorems.hex_36.hex_78.Thm_Formalism_DivisionValues_ReductionFirst_main
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_24.hex_60.Thm_Formalism_L2_Col_IntAt_add
import Theorems.hex_89.hex_86.Thm_Formalism_L2_Col_sub_mul
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_6c.hex_d4.Thm_Formalism_REAL_polar
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_72.hex_44.Thm_GlobalTheory_AdelicU_IsModerate_add
import Theorems.hex_ff.hex_1a.Thm_GlobalTheory_AdelicU_IsModerate_smul
import Theorems.hex_5a.hex_08.Thm_GlobalTheory_AdelicU_IsRestrictedProd_smul
import Theorems.hex_29.hex_10.Thm_GlobalTheory_AdelicU_ModerateGrowth_add
import Theorems.hex_3c.hex_76.Thm_GlobalTheory_AdelicU_embOverOf_val
import Theorems.hex_de.hex_5c.Thm_GlobalTheory_AdelicU_heightGL_one
import Theorems.hex_f1.hex_3d.Thm_GlobalTheory_AdelicU_height_one
import Theorems.hex_6d.hex_40.Thm_GlobalTheory_AdelicU_infEmb_tmul
import Theorems.hex_b0.hex_b7.Thm_GlobalTheory_AdelicU_restrictedEquiv_apply
import Theorems.hex_52.hex_c9.Thm_GlobalTheory_CMVal_coe_latticeSub
import Theorems.hex_5f.hex_2f.Thm_GlobalTheory_Doubling_flatSec_self
import Theorems.hex_c7.hex_f3.Thm_GlobalTheory_Doubling_unitFin_ideleAtInf
import Theorems.hex_b6.hex_ae.Thm_GlobalTheory_Doubling_unitFin_ideleAt_self
import Theorems.hex_34.hex_4b.Thm_GlobalTheory_Doubling_unitInf_ideleAt
import Theorems.hex_f3.hex_2d.Thm_GlobalTheory_Doubling_unitInf_ideleAtInf_self
import Theorems.hex_2e.hex_f6.Thm_GlobalTheory_Doubling_val_aOf
import Theorems.hex_a2.hex_23.Thm_GlobalTheory_Doubling_val_leviOf
import Theorems.hex_a4.hex_48.Thm_GlobalTheory_Grow_IsQuotIntL1_add
import Theorems.hex_ea.hex_2c.Thm_GlobalTheory_Grow_IsQuotIntL1_smul
import Theorems.hex_49.hex_5d.Thm_GlobalTheory_Grow_IsQuotIntL1_zero
import Theorems.hex_61.hex_dd.Thm_GlobalTheory_Grow_ModGrowthExp_add
import Theorems.hex_e3.hex_a4.Thm_GlobalTheory_Grow_ModGrowth_add
import Theorems.hex_0c.hex_49.Thm_GlobalTheory_Grow_RapidDec_add
import Theorems.hex_af.hex_f2.Thm_GlobalTheory_Grow_RapidDec_smul
import Theorems.hex_72.hex_cc.Thm_GlobalTheory_Grow_RapidDec_zero
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_d7.hex_9e.Thm_GlobalTheory_IndefiniteRowSideFullHecke_InvariantRadonFibre_fibreIntegral_mk
import Theorems.hex_02.hex_8f.Thm_GlobalTheory_IntegralMultiples_main
import Theorems.hex_a8.hex_5e.Thm_GlobalTheory_LFun_Bounded_add
import Theorems.hex_ea.hex_5e.Thm_GlobalTheory_LatticeBoundedAction_main
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_cf.hex_f9.Thm_GlobalTheory_LocalNormBound_main
import Theorems.hex_a9.hex_f1.Thm_GlobalTheory_LocalNormNegOne_main
import Theorems.hex_5f.hex_fd.Thm_GlobalTheory_MiscellaneousLemmas_main
import Theorems.hex_57.hex_17.Thm_GlobalTheory_NatMulMemUnitaryExistence_main
import Theorems.hex_60.hex_67.Thm_GlobalTheory_OpTrace_IsHilbertSchmidt_smul
import Theorems.hex_3b.hex_50.Thm_GlobalTheory_OpTrace_IsTraceClass_add
import Theorems.hex_8b.hex_4f.Thm_GlobalTheory_OpTrace_IsTraceClass_smul
import Theorems.hex_e7.hex_e9.Thm_GlobalTheory_Orb_HasOrbInt_add
import Theorems.hex_68.hex_12.Thm_GlobalTheory_Orb_HasOrbInt_smul
import Theorems.hex_15.hex_76.Thm_GlobalTheory_Orb_IsTestArchG_mem
import Theorems.hex_dc.hex_b0.Thm_GlobalTheory_OrbitGrowth_main
import Theorems.hex_4f.hex_d7.Thm_GlobalTheory_PolynomialCoeffEq_main
import Theorems.hex_7a.hex_50.Thm_GlobalTheory_RestrMeas_IsCylProd_smul
import Theorems.hex_6b.hex_8a.Thm_GlobalTheory_RestrMeas_IsHaarProd_smul
import Theorems.hex_7b.hex_f0.Thm_GlobalTheory_RestrMeas_normHaar_self
import Theorems.hex_24.hex_34.Thm_GlobalTheory_SmoothForms_SecondKind_main
import Theorems.hex_ad.hex_80.Thm_GlobalTheory_SmoothForms_exists_filt
import Theorems.hex_19.hex_7b.Thm_GlobalTheory_SmoothForms_filt_ad
import Theorems.hex_ea.hex_d2.Thm_GlobalTheory_SmoothForms_filt_mono
import Theorems.hex_c0.hex_59.Thm_GlobalTheory_SmoothForms_filt_succ
import Theorems.hex_d2.hex_99.Thm_GlobalTheory_SmoothForms_gelf_adjoin_comm
import Theorems.hex_f8.hex_74.Thm_GlobalTheory_SmoothForms_polar_conjTranspose
import Theorems.hex_ed.hex_4f.Thm_GlobalTheory_SplitHecke_IntM_add
import Theorems.hex_b7.hex_b8.Thm_GlobalTheory_T_bicommutant_tensorFactorPerm_mem_span
import Theorems.hex_72.hex_0b.Thm_GlobalTheory_T_commutant_lift_mod_stable_selfAdjoint
import Theorems.hex_a5.hex_f4.Thm_GlobalTheory_T_commutator_glGenerator_tensorWordMapMatrixUnits
import Theorems.hex_e4.hex_f2.Thm_GlobalTheory_T_mem_adjoin_glAction_of_commute_tensorPerm
import Theorems.hex_41.hex_7a.Thm_GlobalTheory_T_permutationWord_gelfandPolynomial_mod_shorter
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
import Theorems.hex_55.hex_a3.Thm_P2M_GlobalTheory_ExistsNatMulIsIntegral__main_38cfb947c5e1
import Theorems.hex_e1.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExtFPf_mul_mem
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
import Theorems.hex_f4.hex_00.Thm_ReciprocityTheory_L2DbarEstimates_CkR_add
import Theorems.hex_b2.hex_8b.Thm_ReciprocityTheory_L2DbarEstimates_Ck_add
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_ce.hex_c1.Thm_ReciprocityTheory_L2DbarEstimates_Holo_add
import Theorems.hex_39.hex_ee.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_add
import Theorems.hex_a1.hex_05.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_add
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
import Theorems.hex_61.hex_9b.Thm_UpperTheory_MU_add
import Theorems.hex_1c.hex_61.Thm_UpperTheory_MU_smul
import Theorems.hex_f4.hex_2f.Thm_UpperTheory_MU_zero
import Theorems.hex_cb.hex_30.Thm_UpperTheory_Reformulated_B_SelectionLemmas_main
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
attribute [local simp] GlobalTheory.AdelicU.embOverOf_val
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
attribute [local simp] GlobalTheory.LocalLattice.hermPairing_apply
attribute [local simp] GlobalTheory.RestrMeas.normHaar_self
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


section
open Matrix Formalism.REAL GlobalTheory.TorFin
namespace UpperTheory.AdjointWordCommutation
open GlobalTheory.SmoothForms
variable {A : Type} [Ring A] [Algebra ℂ A] {n : ℕ} {X : Fin n → Fin n → A}
private theorem mem_mul_of_sup (C B : Subalgebra ℂ A) (h : ∀ a ∈ C, ∀ b ∈ B, a * b = b * a) {z : A}
    (hz : z ∈ C ⊔ B) : z ∈ Subalgebra.toSubmodule C * Subalgebra.toSubmodule B := by
  have hBC : Subalgebra.toSubmodule B * Subalgebra.toSubmodule C ≤
      Subalgebra.toSubmodule C * Subalgebra.toSubmodule B :=
    Submodule.mul_le.2 fun b hb c hc => by
      rw [← h c hc b hb]
      exact Submodule.mul_mem_mul hc hb
  have hCC : Subalgebra.toSubmodule C * Subalgebra.toSubmodule C ≤ Subalgebra.toSubmodule C :=
    Submodule.mul_le.2 fun a ha b hb => show a * b ∈ C from C.mul_mem ha hb
  have hBB : Subalgebra.toSubmodule B * Subalgebra.toSubmodule B ≤ Subalgebra.toSubmodule B :=
    Submodule.mul_le.2 fun a ha b hb => show a * b ∈ B from B.mul_mem ha hb
  have hmul : (Subalgebra.toSubmodule C * Subalgebra.toSubmodule B) *
      (Subalgebra.toSubmodule C * Subalgebra.toSubmodule B) ≤
      Subalgebra.toSubmodule C * Subalgebra.toSubmodule B := by
    calc (Subalgebra.toSubmodule C * Subalgebra.toSubmodule B) *
          (Subalgebra.toSubmodule C * Subalgebra.toSubmodule B)
        = Subalgebra.toSubmodule C * (Subalgebra.toSubmodule B * Subalgebra.toSubmodule C) *
            Subalgebra.toSubmodule B := by simp only [mul_assoc]
      _ ≤ Subalgebra.toSubmodule C * (Subalgebra.toSubmodule C * Subalgebra.toSubmodule B) *
            Subalgebra.toSubmodule B := mul_le_mul' (mul_le_mul' le_rfl hBC) le_rfl
      _ = (Subalgebra.toSubmodule C * Subalgebra.toSubmodule C) *
            (Subalgebra.toSubmodule B * Subalgebra.toSubmodule B) := by simp only [mul_assoc]
      _ ≤ Subalgebra.toSubmodule C * Subalgebra.toSubmodule B := mul_le_mul' hCC hBB
  have h1 : (1 : A) ∈ Subalgebra.toSubmodule C * Subalgebra.toSubmodule B := by
    simpa using Submodule.mul_mem_mul (show (1 : A) ∈ Subalgebra.toSubmodule C from one_mem C)
      (show (1 : A) ∈ Subalgebra.toSubmodule B from one_mem B)
  let S : Subalgebra ℂ A := Submodule.toSubalgebra
    (Subalgebra.toSubmodule C * Subalgebra.toSubmodule B) h1
    (fun x y hx hy => hmul (Submodule.mul_mem_mul hx hy))
  have hle : C ⊔ B ≤ S := by
    refine sup_le (fun c hc => ?_) (fun b hb => ?_)
    · have := Submodule.mul_mem_mul (show c ∈ Subalgebra.toSubmodule C from hc)
        (show (1 : A) ∈ Subalgebra.toSubmodule B from one_mem B)
      rw [mul_one] at this
      exact this
    · have := Submodule.mul_mem_mul (show (1 : A) ∈ Subalgebra.toSubmodule C from one_mem C)
        (show b ∈ Subalgebra.toSubmodule B from hb)
      rw [one_mul] at this
      exact this
  exact hle hz
private theorem mul_mono_left {M N P : Submodule ℂ A} (h : M ≤ N) : M * P ≤ N * P :=
  Submodule.mul_le.2 fun _ hm _ hp => Submodule.mul_mem_mul (h hm) hp
private theorem filtB_ad (hX : GlRel X) (B : Subalgebra ℂ A) (hB : ∀ b ∈ B, ∀ i j, X i j * b = b * X i j)
    (d : ℕ) (i j : Fin n) {y : A} (hy : y ∈ filt X d * Subalgebra.toSubmodule B) :
    X i j * y - y * X i j ∈ filt X d * Subalgebra.toSubmodule B := by
  refine Submodule.mul_induction_on hy ?_ ?_
  · intro m hm b hb
    have hb' : b ∈ B := hb
    have : X i j * (m * b) - m * b * X i j = (X i j * m - m * X i j) * b := by
      simp only [sub_mul, mul_assoc, ← hB b hb' i j]
    rw [this]
    exact Submodule.mul_mem_mul (filt_ad hX d i j hm) hb
  · intro x y hx hy
    have : X i j * (x + y) - (x + y) * X i j = (X i j * x - x * X i j) + (X i j * y - y * X i j) := by
      rw [mul_add, add_mul]; abel
    rw [this]
    exact add_mem hx hy
private theorem blockDiag_left {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ] (P : κ → Matrix ι ι ℂ)
    (N : Matrix (ι × κ) (ι × κ) ℂ) (k : κ) : (blockDiagonal P * N).blockDiag k = P k * N.blockDiag k := by
  ext i j
  simp [Matrix.blockDiag_apply, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.blockDiagonal_apply]
private theorem blockDiag_right {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ] (P : κ → Matrix ι ι ℂ)
    (N : Matrix (ι × κ) (ι × κ) ℂ) (k : κ) : (N * blockDiagonal P).blockDiag k = N.blockDiag k * P k := by
  ext i j
  simp [Matrix.blockDiag_apply, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.blockDiagonal_apply]
private theorem Phi_apply (d : ℕ) {r : ℕ} (b : Fin r → A) (N) :
    Phi X d b N = ∑ k, wordMap X d (N.blockDiag k) * b k := rfl
private theorem Phi_ad (hX : GlRel X) (d : ℕ) {r : ℕ} (b : Fin r → A) (hb : ∀ k i j, X i j * b k = b k * X i j)
    (i j : Fin n) (N) :
    Phi X d b (blockDiagonal (fun _ => polar n d i j) * N - N * blockDiagonal (fun _ => polar n d i j)) =
      X i j * Phi X d b N - Phi X d b N * X i j := by
  rw [Phi_apply, Phi_apply, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [blockDiag_sub, Pi.sub_apply, blockDiag_left, blockDiag_right]
  rw [← GlobalTheory.T.commutator_glGenerator_tensorWordMapMatrixUnits _ _ X hX d i j]
  simp only [sub_mul, mul_assoc, ← hb k i j]
private theorem word_of_comm (hX : GlRel X) (d : ℕ) (M₀ : Matrix (Fin d → Fin n) (Fin d → Fin n) ℂ)
    (h2 : ∀ i j, polar n d i j * M₀ = M₀ * polar n d i j) :
    ∃ c ∈ Algebra.adjoin ℂ (Set.range (gelfA X)), wordMap X d M₀ - c ∈ filt X d := by
  have hcomm : ∀ T : Matrix (Fin d → Fin n) (Fin d → Fin n) ℂ,
      (∀ π, T * permMat n d π = permMat n d π * T) → M₀ * T = T * M₀ := by
    intro T hT
    have hTa := GlobalTheory.T.mem_adjoin_glAction_of_commute_tensorPerm n d T hT
    have hT' : T ∈ Subalgebra.centralizer ℂ {M₀} := by
      refine Algebra.adjoin_le ?_ hTa
      rintro _ ⟨p, rfl⟩
      rw [SetLike.mem_coe, Subalgebra.mem_centralizer_iff]
      rintro g rfl
      exact (h2 p.1 p.2).symm
    exact (Subalgebra.mem_centralizer_iff ℂ).1 hT' M₀ rfl
  have hspan := GlobalTheory.T.bicommutant_tensorFactorPerm_mem_span n d M₀ hcomm
  clear hcomm h2
  induction hspan using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨π, rfl⟩ := hx
    exact GlobalTheory.T.permutationWord_gelfandPolynomial_mod_shorter _ _ X hX d π
  | zero => exact ⟨0, zero_mem _, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨c₁, hc₁, h₁⟩ := hx
    obtain ⟨c₂, hc₂, h₂⟩ := hy
    refine ⟨c₁ + c₂, add_mem hc₁ hc₂, ?_⟩
    have : wordMap X d (x + y) - (c₁ + c₂) = (wordMap X d x - c₁) + (wordMap X d y - c₂) := by
      rw [map_add]; abel
    rw [this]
    exact add_mem h₁ h₂
  | smul a x _ hx =>
    obtain ⟨c, hc, h⟩ := hx
    refine ⟨a • c, Subalgebra.smul_mem _ hc a, ?_⟩
    rw [map_smul, ← smul_sub]
    exact Submodule.smul_mem _ a h
private theorem exists_Phi (B : Subalgebra ℂ A) (d : ℕ) {x : A}
    (hx : x ∈ LinearMap.range (wordMap X d) * Subalgebra.toSubmodule B) :
    ∃ (r : ℕ) (b : Fin r → A) (M : Matrix ((Fin d → Fin n) × Fin r) ((Fin d → Fin n) × Fin r) ℂ),
      (∀ k, b k ∈ B) ∧ Phi X d b M = x := by
  refine Submodule.mul_induction_on hx ?_ ?_
  · intro m hm c hc
    obtain ⟨M', rfl⟩ := LinearMap.mem_range.1 hm
    refine ⟨1, fun _ => c, blockDiagonal fun _ => M', fun _ => hc, ?_⟩
    simp [Phi_apply, blockDiag_blockDiagonal]
  · rintro x y ⟨r, b, M, hb, rfl⟩ ⟨r', b', M', hb', rfl⟩
    refine ⟨r + r', Fin.append b b', blockDiagonal (Fin.append M.blockDiag M'.blockDiag), ?_, ?_⟩
    · intro k
      refine Fin.addCases (fun i => ?_) (fun i => ?_) k <;> simp [hb, hb']
    · simp [Phi_apply, blockDiag_blockDiagonal, Fin.sum_univ_add]
private theorem central_of_filtB (hX : GlRel X) (B : Subalgebra ℂ A)
    (hB : ∀ b ∈ B, ∀ i j, X i j * b = b * X i j) (d : ℕ) :
    ∀ z ∈ filt X d * Subalgebra.toSubmodule B, (∀ i j, X i j * z = z * X i j) →
      z ∈ Algebra.adjoin ℂ (Set.range (gelfA X)) ⊔ B := by
  induction d with
  | zero =>
    intro z hz _
    have h0 : filt X 0 = ⊥ := by simp [filt]
    rw [h0, Submodule.bot_mul] at hz
    rw [(Submodule.mem_bot ℂ).1 hz]
    exact zero_mem _
  | succ d ih =>
    intro z hz hcz
    have hle : filt X (d + 1) * Subalgebra.toSubmodule B ≤
        LinearMap.range (wordMap X d) * Subalgebra.toSubmodule B ⊔
          filt X d * Subalgebra.toSubmodule B := by
      rw [← Submodule.sup_mul]
      exact mul_mono_left (filt_succ d)
    obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.1 (hle hz)
    obtain ⟨r, b, M, hbB, rfl⟩ := exists_Phi B d hx
    have hb : ∀ k i j, X i j * b k = b k * X i j := fun k => hB _ (hbB k)
    let S : Set (Matrix ((Fin d → Fin n) × Fin r) ((Fin d → Fin n) × Fin r) ℂ) :=
      Set.range fun p : Fin n × Fin n => blockDiagonal fun _ : Fin r => polar n d p.1 p.2
    let N := (filt X d * Subalgebra.toSubmodule B).comap (Phi X d b)
    have hS : ∀ x ∈ S, xᴴ ∈ S := by
      rintro _ ⟨p, rfl⟩
      exact ⟨(p.2, p.1), by simp [blockDiagonal_conjTranspose, polar_conjTranspose]⟩
    have hN : ∀ x ∈ S, ∀ y ∈ N, x * y - y * x ∈ N := by
      rintro _ ⟨p, rfl⟩ y' hy'
      show Phi X d b (_ * _ - _ * _) ∈ filt X d * Subalgebra.toSubmodule B
      dsimp only
      rw [Phi_ad hX d b hb]
      exact filtB_ad hX B hB d p.1 p.2 hy'
    have hM : ∀ x ∈ S, x * M - M * x ∈ N := by
      rintro _ ⟨p, rfl⟩
      show Phi X d b (_ * _ - _ * _) ∈ filt X d * Subalgebra.toSubmodule B
      dsimp only
      rw [Phi_ad hX d b hb]
      have e := hcz p.1 p.2
      have : X p.1 p.2 * Phi X d b M - Phi X d b M * X p.1 p.2 =
          -(X p.1 p.2 * y - y * X p.1 p.2) := by
        rw [mul_add, add_mul] at e
        rw [neg_sub, sub_eq_sub_iff_add_eq_add, add_comm (y * X p.1 p.2)]
        exact e
      rw [this]
      exact neg_mem (filtB_ad hX B hB d p.1 p.2 hy)
    obtain ⟨M₀, hMM₀, hM₀⟩ := GlobalTheory.T.commutant_lift_mod_stable_selfAdjoint _ S N hS hN M hM
    have h2 : ∀ k i j, polar n d i j * M₀.blockDiag k = M₀.blockDiag k * polar n d i j := by
      intro k i j
      have e := congrArg (fun Q => Q.blockDiag k) (hM₀ _ ⟨(i, j), rfl⟩)
      simpa [blockDiag_left, blockDiag_right] using e
    choose c hcG hcf using fun k => word_of_comm hX d (M₀.blockDiag k) (h2 k)
    have huT : ∑ k, c k * b k ∈ Algebra.adjoin ℂ (Set.range (gelfA X)) ⊔ B :=
      Subalgebra.sum_mem _ fun k _ => Subalgebra.mul_mem _
        ((le_sup_left : Algebra.adjoin ℂ (Set.range (gelfA X)) ≤ _ ⊔ B) (hcG k))
        ((le_sup_right : B ≤ Algebra.adjoin ℂ (Set.range (gelfA X)) ⊔ B) (hbB k))
    have hw : Phi X d b M + y - ∑ k, c k * b k = Phi X d b (M - M₀) + y +
        ∑ k, (wordMap X d (M₀.blockDiag k) - c k) * b k := by
      rw [map_sub, Phi_apply d b M₀]
      simp only [sub_mul, Finset.sum_sub_distrib]
      abel
    have hwmem : Phi X d b M + y - ∑ k, c k * b k ∈ filt X d * Subalgebra.toSubmodule B := by
      rw [hw]
      exact add_mem (add_mem hMM₀ hy)
        (Submodule.sum_mem _ fun k _ => Submodule.mul_mem_mul (hcf k) (hbB k))
    have hucomm : ∀ i j, X i j * ∑ k, c k * b k = (∑ k, c k * b k) * X i j := by
      intro i j
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← mul_assoc, gelf_adjoin_comm hX (hcG k) i j, mul_assoc, hb k i j, ← mul_assoc]
    have hwcomm : ∀ i j, X i j * (Phi X d b M + y - ∑ k, c k * b k) =
        (Phi X d b M + y - ∑ k, c k * b k) * X i j := by
      intro i j
      rw [mul_sub, sub_mul, hcz i j, hucomm i j]
    have hmem := ih _ hwmem hwcomm
    have e : Phi X d b M + y = (Phi X d b M + y - ∑ k, c k * b k) + ∑ k, c k * b k := by abel
    rw [e]
    exact add_mem hmem huT
private theorem main (hX : GlRel X) (B : Subalgebra ℂ A)
    (hB : ∀ b ∈ B, ∀ i j, X i j * b = b * X i j) (z : A)
    (hz : z ∈ Algebra.adjoin ℂ (Set.range fun p : Fin n × Fin n => X p.1 p.2) ⊔ B)
    (hc : ∀ i j, X i j * z = z * X i j) : z ∈ Algebra.adjoin ℂ (Set.range (gelfA X)) ⊔ B := by
  have hcomm : ∀ a ∈ Algebra.adjoin ℂ (Set.range fun p : Fin n × Fin n => X p.1 p.2),
      ∀ b ∈ B, a * b = b * a := by
    intro a ha b hb
    have hcen : a ∈ Subalgebra.centralizer ℂ {b} := by
      refine Algebra.adjoin_le ?_ ha
      rintro _ ⟨p, rfl⟩
      rw [SetLike.mem_coe, Subalgebra.mem_centralizer_iff]
      rintro g rfl
      exact (hB g hb p.1 p.2).symm
    exact ((Subalgebra.mem_centralizer_iff ℂ).1 hcen b rfl).symm
  have hz' := mem_mul_of_sup _ B hcomm hz
  obtain ⟨d, hd⟩ : ∃ d, z ∈ filt X d * Subalgebra.toSubmodule B := by
    refine Submodule.mul_induction_on hz' ?_ ?_
    · intro m hm b hb
      obtain ⟨d, hd⟩ := exists_filt (show m ∈ Algebra.adjoin ℂ (Set.range fun p : Fin n × Fin n => X p.1 p.2) from hm)
      exact ⟨d, Submodule.mul_mem_mul hd hb⟩
    · rintro x y ⟨d₁, h₁⟩ ⟨d₂, h₂⟩
      exact ⟨max d₁ d₂, add_mem (mul_mono_left (filt_mono (le_max_left _ _)) h₁)
        (mul_mono_left (filt_mono (le_max_right _ _)) h₂)⟩
  exact central_of_filtB hX B hB d z hd hc
end UpperTheory.AdjointWordCommutation
end

set_option autoImplicit false
open Matrix Formalism.REAL GlobalTheory.TorFin
namespace UpperTheory
theorem _root_.solution :
    ∀ (A : Type) [Ring A] [Algebra ℂ A] (n : ℕ) (X : Fin n → Fin n → A), GlRel X → ∀ B : Subalgebra ℂ A, (∀ b ∈ B, ∀ i j, X i j * b = b * X i j) → ∀ z ∈ Algebra.adjoin ℂ (Set.range fun p : Fin n × Fin n => X p.1 p.2) ⊔ B, (∀ i j, X i j * z = z * X i j) → z ∈ Algebra.adjoin ℂ (Set.range (GlobalTheory.SmoothForms.gelfA X)) ⊔ B := by
  intro A _ _ n X hX B hB z hz hc
  exact UpperTheory.AdjointWordCommutation.main hX B hB z hz hc
end UpperTheory
