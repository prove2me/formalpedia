-- Prove2me | solution 1 for GlobalTheory.BorelChar.bchar_laU_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T02:00:37.797071+00:00
-- url     : https://prove2.me/submissions/50e72b63-2a68-4d35-8200-c56c9f026cc8

import Mathlib
import Definitions.hex_49.hex_54.Def_Formalism_LocalToGlobal_ProjectiveLattices_FrameEx
import Definitions.hex_56.hex_96.Def_Formalism_LocalToGlobal_ProjectiveLattices_FrameExBor
import Definitions.hex_46.hex_29.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_EvaluationLawsGenericFramesAtlasHold
import Definitions.hex_e9.hex_37.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_NormDiagEqNormBdiag
import Definitions.hex_3b.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ProdSplitConjugateEmbeddings
import Theorems.hex_2a.hex_38.Thm_GlobalTheory_BorelChar_prod_shift_eq_prod_ite
import Theorems.hex_15.hex_d6.Thm_GlobalTheory_BorelChar_prod_reflect_eq_prod_ite
import Theorems.hex_41.hex_40.Thm_GlobalTheory_BorelChar_relabel_injective
import Theorems.hex_ac.hex_57.Thm_GlobalTheory_BorelChar_prod_split_conjugate_embeddings
import Theorems.hex_3a.hex_c9.Thm_GlobalTheory_BorelChar_borel_diagonal_positive
import Theorems.hex_63.hex_48.Thm_GlobalTheory_BorelChar_borel_diagonal_negative
import Theorems.hex_0a.hex_5e.Thm_Formalism_FrobeniusOrbits_Final_cmType
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_e1.hex_65.Thm_Formalism_L2_Pj_bor_diag_ne
import Theorems.hex_53.hex_71.Thm_P2M_RH_Formalism_L2_Pj_relab_rt_iff_d9c75f7fe5dfa67f
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_71.hex_b8.Thm_GlobalTheory_AbLaw_CechOne_kerEquiv_val
import Theorems.hex_ef.hex_d3.Thm_GlobalTheory_AbLaw_ExtProd_secMulHom_tmul
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_dc.hex_a4.Thm_GlobalTheory_CMLattice_embAll_apply
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_a3.hex_71.Thm_GlobalTheory_FiniteFlatKilled_postcomp_apply
import Theorems.hex_3a.hex_23.Thm_GlobalTheory_FramePeriod_cmType
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_ba.hex_83.Thm_GlobalTheory_HopfQuot_ev_tmul
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_f8.hex_c6.Thm_GlobalTheory_KuennethOne_appLE_rs
import Theorems.hex_1e.hex_6f.Thm_GlobalTheory_KuennethOne_rs_appLE
import Theorems.hex_58.hex_09.Thm_GlobalTheory_KuennethOne_rs_rs
import Theorems.hex_d5.hex_c5.Thm_GlobalTheory_KuennethOne_rs_self
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_5a.hex_d8.Thm_GlobalTheory_PairingLevels_Rep_congr
import Theorems.hex_7b.hex_78.Thm_GlobalTheory_PerMove_bor_diag_ne
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_da.hex_ba.Thm_GlobalTheory_SqZero_ptsMap_apply
import Theorems.hex_29.hex_73.Thm_GlobalTheory_UU_mem_kSubgroup
import Theorems.hex_5c.hex_68.Thm_GlobalTheory_WeilMul_CommV_congr
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_8f.hex_63.Thm_GlobalTheory_coe_modNEquivTorsion_mk
import Theorems.hex_7f.hex_a6.Thm_GlobalTheory_laurentEval_single
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_73.hex_57.Thm_GlobalTheory_torusCoord_apply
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
import Theorems.hex_67.hex_ef.Thm_P2M_Formalism_L2_Pj_conjEmb_eq__26248f377665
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
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_96.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_congr
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_fb.hex_c8.Thm_ReciprocityTheory_L2DbarEstimates_Y_fn_hom_zero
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
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.AbLaw.CechOne.kerEquiv_val
attribute [local simp] GlobalTheory.AbLaw.ExtProd.secMulHom_tmul
attribute [local simp] GlobalTheory.AbLaw.SecOnR.baseChangeEquiv_tmul
attribute [local simp] GlobalTheory.AbLaw.cechLBBaseChangeIso_hom
attribute [local simp] GlobalTheory.CMLattice.embAll_apply
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.FiniteFlatKilled.postcomp_apply
attribute [local simp] GlobalTheory.GrSum.map_of
attribute [local simp] GlobalTheory.HopfQuot.ev_tmul
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.HostModel.hypDatum_p
attribute [local simp] GlobalTheory.HostModel.hypDatum_q
attribute [local simp] GlobalTheory.KuennethOne.appLE_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_appLE
attribute [local simp] GlobalTheory.KuennethOne.rs_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_self
attribute [local simp] GlobalTheory.LB.pullbackIso_hom
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.homAppLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.SqZero.ptsMap_apply
attribute [local simp] GlobalTheory.UU.mem_kSubgroup
attribute [local simp] GlobalTheory.Wick.dividedContraction_one
attribute [local simp] GlobalTheory.coe_modNEquivTorsion_mk
attribute [local simp] GlobalTheory.laurentEval_single
attribute [local simp] GlobalTheory.locCubeMap_app_toLocCube
attribute [local simp] GlobalTheory.locCubeMap_id
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GlobalTheory.restrictPoints_val
attribute [local simp] GlobalTheory.torusCoord_apply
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
attribute [local simp] ReciprocityTheory.L2DbarEstimates.Y.fn_hom_zero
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
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj
noncomputable section
open GlobalTheory GlobalTheory.BorelChar
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E}
  {l : Level H} {r : ℕ}
variable {Dw : Datum H} {Xo : Moduli Dw l} {c : Coeff l} {σ : c.F →+* ℂ}
namespace GlobalTheory.BorelChar
theorem _root_.solution (U : Unf Xo c σ r) (hσ : GoodEmb c σ) (hU : IsUnf U) (k : U.Comp)
    (b : Frame (U.X k).Ψ r) (hb : b ∈ Bor (U.X k).Ψ r) (a : (E →+* ℂ) × ℕ → ℕ) (n m : ℕ) (hm : n = m + m) :
    bchar (laU U a n k) b = bdet (U.X k) b ^ m *
      ∏ τ : E →+* ℂ, ∏ i : Fin (Dw.mult τ), bdiag (U.X k) b (relab c σ τ) i ^ a (τ, i) := by
  classical
  have hn2 : n / 2 = m := by omega
  have hinj := relabel_injective (E := E) c σ
  have hbij : Function.Bijective (relab (E := E) c σ) := ⟨hinj, Finite.injective_iff_surjective.1 hinj⟩
  have hRinv : ∀ τ', relab c σ (Function.invFun (relab c σ) τ') = τ' := Function.rightInverse_invFun hbij.2
  have hp0r : (U.X k).p0 ≤ r := (U.X k).p0_le
  have hpos : ∀ τ, relab c σ τ ∈ (U.X k).Ψ → (U.X k).p0 + Dw.mult τ = r := by
    intro τ h
    have h1 : τ (H.rt : E) = H.rt0 := (relab_rt_iff c σ hσ τ).1 (((hU.2.1 k).2 _).1 h)
    have hm : Dw.mult τ = Dw.p := by unfold Datum.mult; rw [if_pos h1]
    have h2 := hU.1
    rw [(hU.2.1 k).1, hm]
    omega
  have hneg : ∀ τ, relab c σ τ ∉ (U.X k).Ψ → Dw.mult τ = (U.X k).p0 := by
    intro τ h
    have h1 : ¬ τ (H.rt : E) = H.rt0 := fun h1 => h (((hU.2.1 k).2 _).2 ((relab_rt_iff c σ hσ τ).2 h1))
    have hm : Dw.mult τ = Dw.q := by unfold Datum.mult; rw [if_neg h1]
    rw [(hU.2.1 k).1, hm]
  rw [prod_split_conjugate_embeddings hbij (U.X k)]
  have hfac : ∀ τ' : (U.X k).Ψ, ∏ j : Fin r, b τ' j j ^ laU U a n k τ' j =
      (∏ j : Fin r, b τ' j j ^ (if (U.X k).p0 ≤ (j : ℕ) then (1 : ℤ) else -1)) ^ m *
      ((∏ i : Fin (Dw.mult (Function.invFun (relab c σ) τ'.1)),
          bdiag (U.X k) b (relab c σ (Function.invFun (relab c σ) τ'.1)) i ^
            a (Function.invFun (relab c σ) τ'.1, i)) *
        ∏ i : Fin (Dw.mult (Function.invFun (relab c σ) (conjEmb τ'.1))),
          bdiag (U.X k) b (relab c σ (Function.invFun (relab c σ) (conjEmb τ'.1))) i ^
            a (Function.invFun (relab c σ) (conjEmb τ'.1), i)) := by
    intro τ'
    have hτ1 := hRinv τ'.1
    have hτ2 := hRinv (conjEmb τ'.1)
    have hm1 : (U.X k).p0 + Dw.mult (Function.invFun (relab c σ) τ'.1) = r :=
      hpos _ (by rw [hτ1]; exact τ'.2)
    have hm2 : Dw.mult (Function.invFun (relab c σ) (conjEmb τ'.1)) = (U.X k).p0 :=
      hneg _ (by rw [hτ2, conjEmb_eq']; exact ((U.X k).cmType τ'.1).1 τ'.2)
    have hsplit : ∀ j : Fin r, b τ' j j ^ laU U a n k τ' j =
        (b τ' j j ^ (if (U.X k).p0 ≤ (j : ℕ) then (1 : ℤ) else -1)) ^ m *
        ((if (U.X k).p0 ≤ (j : ℕ) then
            b τ' j j ^ a (Function.invFun (relab c σ) τ'.1, (j : ℕ) - (U.X k).p0) else 1) *
          (if (j : ℕ) < (U.X k).p0 then
            (b τ' j j)⁻¹ ^ a (Function.invFun (relab c σ) (conjEmb τ'.1), (U.X k).p0 - 1 - (j : ℕ)) else 1)) := by
      intro j
      have hb0 := bor_diag_ne (U.X k) hb τ' j
      have hlaU : laU U a n k τ' j = if (U.X k).p0 ≤ (j : ℕ) then
          (a (Function.invFun (relab c σ) τ'.1, (j : ℕ) - (U.X k).p0) : ℤ) + ((n / 2 : ℕ) : ℤ)
          else -(a (Function.invFun (relab c σ) (conjEmb τ'.1), (U.X k).p0 - 1 - (j : ℕ)) : ℤ) - ((n / 2 : ℕ) : ℤ) :=
        rfl
      rw [hlaU]
      by_cases hj : (U.X k).p0 ≤ (j : ℕ)
      · rw [if_pos hj, if_pos hj, if_pos hj, if_neg (by omega)]
        simp only [hn2, zpow_add₀ hb0, zpow_natCast, zpow_one, mul_one]
        ring
      · rw [if_neg hj, if_neg hj, if_neg hj, if_pos (by omega)]
        simp only [hn2, sub_eq_add_neg, zpow_add₀ hb0, zpow_neg, zpow_natCast, zpow_one, inv_pow, one_mul]
        ring
    rw [Finset.prod_congr rfl (fun j _ => hsplit j), Finset.prod_mul_distrib, Finset.prod_pow,
      Finset.prod_mul_distrib]
    congr 2
    · rw [hτ1]
      calc ∏ j : Fin r, (if (U.X k).p0 ≤ (j : ℕ) then
              b τ' j j ^ a (Function.invFun (relab c σ) τ'.1, (j : ℕ) - (U.X k).p0) else 1)
          = ∏ j : Fin r, (if (U.X k).p0 ≤ (j : ℕ) then
              (fun j' : ℕ => if h : j' < r then
                b τ' ⟨j', h⟩ ⟨j', h⟩ ^ a (Function.invFun (relab c σ) τ'.1, j' - (U.X k).p0) else 1) j
              else 1) := by
            refine Finset.prod_congr rfl (fun j _ => ?_)
            simp [j.isLt]
        _ = ∏ i : Fin (Dw.mult (Function.invFun (relab c σ) τ'.1)),
              (fun j' : ℕ => if h : j' < r then
                b τ' ⟨j', h⟩ ⟨j', h⟩ ^ a (Function.invFun (relab c σ) τ'.1, j' - (U.X k).p0) else 1)
                ((U.X k).p0 + i) := (prod_shift_eq_prod_ite _ _ _ hm1 (fun j' : ℕ => if h : j' < r then
                b τ' ⟨j', h⟩ ⟨j', h⟩ ^ a (Function.invFun (relab c σ) τ'.1, j' - (U.X k).p0) else 1)).symm
        _ = ∏ i : Fin (Dw.mult (Function.invFun (relab c σ) τ'.1)),
              bdiag (U.X k) b τ'.1 i ^ a (Function.invFun (relab c σ) τ'.1, i) := by
            refine Finset.prod_congr rfl (fun i _ => ?_)
            have hi : (U.X k).p0 + (i : ℕ) < r := by have := i.isLt; omega
            rw [borel_diagonal_positive _ _ _ τ'.2 _ hi]
            simp [hi]
    · rw [hτ2]
      calc ∏ j : Fin r, (if (j : ℕ) < (U.X k).p0 then
              (b τ' j j)⁻¹ ^ a (Function.invFun (relab c σ) (conjEmb τ'.1), (U.X k).p0 - 1 - (j : ℕ)) else 1)
          = ∏ j : Fin r, (if (j : ℕ) < (U.X k).p0 then
              (fun j' : ℕ => if h : j' < r then
                (b τ' ⟨j', h⟩ ⟨j', h⟩)⁻¹ ^ a (Function.invFun (relab c σ) (conjEmb τ'.1), (U.X k).p0 - 1 - j')
                else 1) j
              else 1) := by
            refine Finset.prod_congr rfl (fun j _ => ?_)
            simp [j.isLt]
        _ = ∏ i : Fin (Dw.mult (Function.invFun (relab c σ) (conjEmb τ'.1))),
              (fun j' : ℕ => if h : j' < r then
                (b τ' ⟨j', h⟩ ⟨j', h⟩)⁻¹ ^ a (Function.invFun (relab c σ) (conjEmb τ'.1), (U.X k).p0 - 1 - j')
                else 1) ((U.X k).p0 - 1 - i) := (prod_reflect_eq_prod_ite _ _ _ hm2 hp0r (fun j' : ℕ => if h : j' < r then
                (b τ' ⟨j', h⟩ ⟨j', h⟩)⁻¹ ^ a (Function.invFun (relab c σ) (conjEmb τ'.1), (U.X k).p0 - 1 - j')
                else 1)).symm
        _ = ∏ i : Fin (Dw.mult (Function.invFun (relab c σ) (conjEmb τ'.1))),
              bdiag (U.X k) b (conjEmb τ'.1) i ^ a (Function.invFun (relab c σ) (conjEmb τ'.1), i) := by
            refine Finset.prod_congr rfl (fun i _ => ?_)
            have hi0 := i.isLt
            have hi : (U.X k).p0 - 1 - (i : ℕ) < r := by omega
            have hii : (U.X k).p0 - 1 - ((U.X k).p0 - 1 - (i : ℕ)) = i := by omega
            rw [borel_diagonal_negative _ _ _ τ'.2 _ hi]
            simp [hi, hii]
  rw [show bchar (laU U a n k) b =
      ∏ τ' : (U.X k).Ψ, ∏ j : Fin r, b τ' j j ^ laU U a n k τ' j from rfl]
  rw [Finset.prod_congr rfl (fun τ' _ => hfac τ')]
  conv_lhs => rw [Finset.prod_mul_distrib, Finset.prod_pow]
  rfl
end GlobalTheory.BorelChar
