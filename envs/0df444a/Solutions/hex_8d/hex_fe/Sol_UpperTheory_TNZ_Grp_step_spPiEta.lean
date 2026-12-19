-- Prove2me | solution 1 for UpperTheory.TNZ.Grp.step_spPiEta
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-18T12:27:36.039483+00:00
-- url     : https://prove2.me/submissions/e12de2d5-5932-4ac0-b780-aa49004e01f7

import Definitions.hex_5d.hex_05.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_NonzeroBasicTwistOfSpecialForm
import Definitions.hex_60.hex_b7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_TensorVector
import Definitions.hex_ae.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsIrreducibleSecondFactorOfIrreducibleProduct
import Definitions.hex_8f.hex_b8.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_NotInSupportOfSubsingleton
import Definitions.hex_ad.hex_78.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_EmbedsLevelZeroDepthZero
import Definitions.hex_cb.hex_08.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_PSpPiEta
import Theorems.hex_e6.hex_b7.Thm_UpperTheory_TNZ_Grp_P_spPiEta_twD_hasDetVec
import Theorems.hex_23.hex_23.Thm_UpperTheory_TNZ_Grp_P_spPiEta_twD_isSmooth
import Theorems.hex_19.hex_6b.Thm_UpperTheory_TNZ_Grp_P_spPiEta_jacU_eq_jac
import Theorems.hex_42.hex_29.Thm_Formalism_ELL_FormalGroupQuadraticJets_hv
import Theorems.hex_e6.hex_c3.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_id
import Theorems.hex_23.hex_07.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_ext
import Theorems.hex_2e.hex_d1.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_ext
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_eb.hex_a3.Thm_Formalism_FourierDecayAlt_P_RootChangeOfVariables_jac
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
import Theorems.hex_93.hex_00.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_Equi_trans
import Theorems.hex_0f.hex_1a.Thm_Formalism_L2_Col_SameAt_trans
import Theorems.hex_45.hex_c5.Thm_Formalism_L2_DIV_QLocTied_val
import Theorems.hex_09.hex_37.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_s
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_94.hex_b9.Thm_Formalism_L2_NG_AlgWt_Iso_trans
import Theorems.hex_a1.hex_50.Thm_Formalism_L2_NG_IsoRep_trans
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_fe.hex_f2.Thm_Formalism_L2_Th1_A_CubeR_mem_range
import Theorems.hex_10.hex_ec.Thm_Formalism_L2_Th1_E_AnaSys_Rd_id
import Theorems.hex_3d.hex_1c.Thm_Formalism_L2_Th1_F_TaylorWp_T_id
import Theorems.hex_94.hex_24.Thm_Formalism_MainNotions_LevelRaisingOperators_IsMul_ext
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_4a.hex_43.Thm_GlobalTheory_ConvFE_jac
import Theorems.hex_44.hex_24.Thm_GlobalTheory_CoverGlue_mem_range
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_02.hex_ac.Thm_GlobalTheory_Cut_ShaBound_LocTriv_mem_range
import Theorems.hex_32.hex_ac.Thm_GlobalTheory_EX_Scales_mem_univ
import Theorems.hex_a2.hex_a7.Thm_GlobalTheory_EllipticCM_IsAnalyticIso_ext
import Theorems.hex_eb.hex_87.Thm_GlobalTheory_Fc_Built_intro
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_61.hex_76.Thm_GlobalTheory_FullPoint_IsFibre_ext
import Theorems.hex_47.hex_a2.Thm_GlobalTheory_GalTheta_IsTr_trans
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_78.hex_9e.Thm_GlobalTheory_GeoGraft_Keeps_trans
import Theorems.hex_26.hex_b0.Thm_GlobalTheory_HeckeTate_IsUnimod_ext
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_19.hex_f2.Thm_GlobalTheory_IsGradedMap_codRestrict
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_44.hex_31.Thm_GlobalTheory_KeyLine_IsLinePt_trans
import Theorems.hex_83.hex_4f.Thm_GlobalTheory_LamTie_IsLam_range
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_b1.hex_23.Thm_GlobalTheory_LocM_At_GIso_ext
import Theorems.hex_8c.hex_e6.Thm_GlobalTheory_LocM_NatCorr_trans
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_0a.hex_00.Thm_GlobalTheory_MemLoc_InvCris_mem_range
import Theorems.hex_f0.hex_54.Thm_GlobalTheory_Mem_Col2_ColIn_Ok_hm
import Theorems.hex_8d.hex_b9.Thm_GlobalTheory_Mem_Top_Bl_StepW_trans
import Theorems.hex_c5.hex_6e.Thm_GlobalTheory_Mem_Top_GroupRetwisting_Step_trans
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_48.hex_2f.Thm_GlobalTheory_SS_FrobLB_Fix_id
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_85.hex_54.Thm_GlobalTheory_SmGL_IsSubquotient_of_surjective
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_92.hex_08.Thm_GlobalTheory_SmGL_ProdIrr_exists_indSp_apply_one
import Theorems.hex_06.hex_77.Thm_GlobalTheory_SmGL_isSmooth_jac
import Theorems.hex_d4.hex_88.Thm_GlobalTheory_SmGL_isSmooth_parInd
import Theorems.hex_bb.hex_5e.Thm_GlobalTheory_SmGL_isSmooth_piTensor
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_10.hex_d7.Thm_GlobalTheory_Svd_StdTie_intro
import Theorems.hex_4c.hex_4a.Thm_GlobalTheory_ThetaAffineGlue_IsMap_id
import Theorems.hex_fa.hex_62.Thm_GlobalTheory_ToricDistribution_Corr_val
import Theorems.hex_39.hex_94.Thm_GlobalTheory_TwistChoice_OverOnePair_trans
import Theorems.hex_ae.hex_c7.Thm_GlobalTheory_TwistChoice_SameExport_trans
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_39.hex_c4.Thm_P2M_Formalism_MainNotions_BridgeLemma__c3eqv_Carry_trans_9a77edd08c59
import Theorems.hex_88.hex_4b.Thm_PI_LocMassTypW_SD_ext
import Theorems.hex_94.hex_d6.Thm_PI_UnitaryGroupMassFormula_LocJacTyp_SD_ext
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_b3.hex_6a.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hsub
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext
import Theorems.hex_52.hex_5b.Thm_UpperTheory_TNZ_step_tensorVec


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL ValuativeRel Matrix
open scoped TensorProduct
open UpperTheory UpperTheory.TNZ UpperTheory.TNZ.Grp
namespace UpperTheory.TNZ.Grp
theorem _root_.solution {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    {n : ℕ} (G : Grp k n) : G.SpecialRepresentationEtaProp := by
  unfold SpecialRepresentationEtaProp
  intro hLift Y _ _ τ hsm hdet
  obtain ⟨v, hv0, hv⟩ := step_tensorVec k G.s G.d Y (G.twD τ) G.μ
    (fun a => P_spPiEta.twD_hasDetVec G τ a (hdet a))
  have hsm' : IsSmooth (piTensor (G.twD τ)) :=
    isSmooth_piTensor fun a => P_spPiEta.twD_isSmooth G τ a (hsm a)
  obtain ⟨f, hf1, -⟩ := GlobalTheory.SmGL.ProdIrr.exists_indSp_apply_one G.e (piTensor (G.twD τ)) hsm' v
  let φ := Model.evalOne G.e (Representation.IntertwiningMap.id (multiProd G.e (G.twD τ)))
  have hφ : φ (Submodule.Quotient.mk f) = v := hf1
  let T : Subrepresentation (piTensor (G.twD τ)) := φ.range
  have hmem : ∀ x, φ x ∈ T.toSubmodule := fun x =>
    (Representation.IntertwiningMap.mem_range _ _ _ _).2 ⟨x, rfl⟩
  let ψ : (jac G.e (multiProd G.e (G.twD τ))).IntertwiningMap T.toRepresentation :=
    ⟨LinearMap.codRestrict T.toSubmodule φ.toLinearMap hmem, fun g => LinearMap.ext fun x => Subtype.ext (φ.isIntertwining _ _ g x)⟩
  have hψ : Function.Surjective ψ := by
    rintro ⟨w, hw⟩
    obtain ⟨x, rfl⟩ := (Representation.IntertwiningMap.mem_range _ _ _ _).1 hw
    exact ⟨x, rfl⟩
  have hsub : IsSubquotient T.toRepresentation (jac G.e (multiProd G.e (G.twD τ))) :=
    IsSubquotient.of_surjective ψ hψ
  have hη : G.HasEtaVec T.toRepresentation := by
    refine ⟨⟨v, hφ ▸ hmem _⟩, fun h => hv0 (congrArg Subtype.val h), fun m hm => ?_⟩
    apply Subtype.ext
    exact hv m fun a => hm a (Set.mem_univ a)
  obtain ⟨y, hy0, hy⟩ := hLift _ _ _ T.toRepresentation
    (isSmooth_jac G.e (isSmooth_parInd _ _)) hsub hη
  refine ⟨y, hy0, fun m hm => ?_⟩
  exact (P_spPiEta.jacU_eq_jac G _ m hm y).trans (hy m hm)
end UpperTheory.TNZ.Grp
