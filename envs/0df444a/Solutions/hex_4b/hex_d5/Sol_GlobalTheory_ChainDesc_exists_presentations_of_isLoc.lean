-- Prove2me | solution 1 for GlobalTheory.ChainDesc.exists_presentations_of_isLoc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-18T01:57:59.468493+00:00
-- url     : https://prove2.me/submissions/0e52488e-c336-4de4-a9d4-30ec7cdb804a

import Mathlib
import Definitions.hex_75.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CrdInjective
import Definitions.hex_20.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoordinatesMatrixActionFreeModuleStatement
import Definitions.hex_e2.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FactorThroughMonoLocalLiftsStatement
import Definitions.hex_1b.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuotientMatrixActionCoordinatesStatement
import Definitions.hex_ec.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalChainsGlueRootOfP
import Theorems.hex_47.hex_03.Thm_GlobalTheory_ChainDesc_exists_fac_of_latOf_le
import Theorems.hex_a0.hex_bd.Thm_GlobalTheory_ChainDesc_latOf_smulHom
import Theorems.hex_b9.hex_ac.Thm_GlobalTheory_ChainDesc_isIso_genRes_map_smulHom_of_root
import Theorems.hex_0b.hex_24.Thm_GlobalTheory_ChainDesc_exists_action_of_fac
import Theorems.hex_58.hex_6b.Thm_Formalism_L2_Pj_FrCov_Rl_map
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_d0.hex_cf.Thm_GlobalTheory_AbLaw_lbSheaf_isQuasicoherent
import Theorems.hex_d0.hex_a1.Thm_GlobalTheory_AbelianExp_HolOn_comp
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_91.hex_c3.Thm_GlobalTheory_ArcQ_ThMul_refl
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_a3.hex_a1.Thm_GlobalTheory_AugCot_map_comp
import Theorems.hex_3f.hex_35.Thm_GlobalTheory_Cartier_IsRegularFn_mem
import Theorems.hex_e4.hex_dc.Thm_GlobalTheory_CompHt_IsHTFrameCp_mem
import Theorems.hex_92.hex_44.Thm_GlobalTheory_CompHt_PointOver_act
import Theorems.hex_77.hex_1d.Thm_GlobalTheory_ComplexPointsGroup_IsContFamily_comp
import Theorems.hex_c4.hex_c3.Thm_GlobalTheory_Conormal_map_comp
import Theorems.hex_f0.hex_44.Thm_GlobalTheory_Cris_Thick_Hom_mem
import Theorems.hex_50.hex_22.Thm_GlobalTheory_DedekindExt_Agree_comp
import Theorems.hex_b3.hex_d5.Thm_GlobalTheory_Degen_FormalEmb_Rel_comp
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_3a.hex_b0.Thm_GlobalTheory_Ex_RealAt_comp
import Theorems.hex_28.hex_c8.Thm_GlobalTheory_FamRep_IsTM_comp
import Theorems.hex_89.hex_37.Thm_GlobalTheory_FlatLine_ConstSec_ext
import Theorems.hex_8b.hex_7e.Thm_GlobalTheory_FormTies_ProductsShort_mem
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_a7.hex_09.Thm_GlobalTheory_FormalPoint_HasCoords_comp
import Theorems.hex_cf.hex_b9.Thm_GlobalTheory_FormalValue_HasCoords_comp
import Theorems.hex_05.hex_b0.Thm_GlobalTheory_FrameBiextId_hF
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_01.hex_78.Thm_GlobalTheory_FrameFinite_Det_comp
import Theorems.hex_df.hex_e6.Thm_GlobalTheory_FrameGen_Rel_refl
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_d1.hex_18.Thm_GlobalTheory_FramedBaseChange_refl
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_61.hex_76.Thm_GlobalTheory_FullPoint_IsFibre_ext
import Theorems.hex_e9.hex_d2.Thm_GlobalTheory_GenSystem_Rel_comp
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_dd.hex_74.Thm_GlobalTheory_GradedPieces_Diag_refl
import Theorems.hex_f2.hex_81.Thm_GlobalTheory_GradedPieces_Diag_symm
import Theorems.hex_7b.hex_34.Thm_GlobalTheory_GradedPieces_Diag_trans
import Theorems.hex_10.hex_94.Thm_GlobalTheory_HTLat_OmegaRank_Corr_comp
import Theorems.hex_ef.hex_17.Thm_GlobalTheory_Harm_IsPerp_act
import Theorems.hex_26.hex_b0.Thm_GlobalTheory_HeckeTate_IsUnimod_ext
import Theorems.hex_7a.hex_d4.Thm_GlobalTheory_HermLB_Isometric_refl
import Theorems.hex_96.hex_b7.Thm_GlobalTheory_HilbertSamuel_Data_MulStable_mem
import Theorems.hex_84.hex_95.Thm_GlobalTheory_HolHom_HolAt_comp
import Theorems.hex_25.hex_f7.Thm_GlobalTheory_HolHom_IsDerivAt_comp
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_e0.hex_2d.Thm_GlobalTheory_IntegralExpansion_SecIsMul_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_d4.hex_fc.Thm_GlobalTheory_IsAlgebraicIn_comp
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_e0.hex_0a.Thm_GlobalTheory_IsPolynomialFunction_comp
import Theorems.hex_e0.hex_3d.Thm_GlobalTheory_IsRigFrame_comp
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_80.hex_28.Thm_GlobalTheory_JetSer_Related_refl
import Theorems.hex_e1.hex_6e.Thm_GlobalTheory_KTrivSpread_TrivAlong_comp
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_e2.hex_15.Thm_GlobalTheory_LevQuot_SemiTwist_comp
import Theorems.hex_25.hex_17.Thm_GlobalTheory_LevelTheta_Above_comp
import Theorems.hex_f2.hex_97.Thm_GlobalTheory_LocLift_IsExp_comp
import Theorems.hex_b1.hex_23.Thm_GlobalTheory_LocM_At_GIso_ext
import Theorems.hex_8c.hex_e6.Thm_GlobalTheory_LocM_NatCorr_trans
import Theorems.hex_92.hex_61.Thm_GlobalTheory_LocalQuad_HermClass_Congr_refl
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_f3.hex_a9.Thm_GlobalTheory_MapToProj_Propor_comp
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_27.hex_e5.Thm_GlobalTheory_ModelSum_map_comp
import Theorems.hex_6d.hex_47.Thm_GlobalTheory_MoveCalc_Carry_comp
import Theorems.hex_ed.hex_b0.Thm_GlobalTheory_PerfectPairing_Val_comp
import Theorems.hex_b7.hex_e8.Thm_GlobalTheory_PolFan_IsCone_comp
import Theorems.hex_93.hex_6e.Thm_GlobalTheory_PolFan_IsFine_comp
import Theorems.hex_ba.hex_90.Thm_GlobalTheory_PolFibre_refl
import Theorems.hex_53.hex_87.Thm_GlobalTheory_PowUnif_IsHolFamily_comp
import Theorems.hex_f3.hex_ce.Thm_GlobalTheory_ProjBlowup_Proportional_comp
import Theorems.hex_4f.hex_7f.Thm_GlobalTheory_PureType_IsHomFamily_comp
import Theorems.hex_d4.hex_21.Thm_GlobalTheory_QCoh_mono_pullback_map
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_55.hex_91.Thm_GlobalTheory_RelExp_HolAt_comp
import Theorems.hex_cf.hex_35.Thm_GlobalTheory_RepUniq_Frame_comp
import Theorems.hex_6d.hex_ab.Thm_GlobalTheory_RepUniq_Same_comp
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_1f.hex_25.Thm_GlobalTheory_RigidGeneric_Pulls_comp
import Theorems.hex_d7.hex_ef.Thm_GlobalTheory_RingChain_RChain_Map_refl
import Theorems.hex_2e.hex_33.Thm_GlobalTheory_RingIface_X_le
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_a8.hex_d7.Thm_GlobalTheory_SS_FrobLB_Fix_comp
import Theorems.hex_48.hex_2f.Thm_GlobalTheory_SS_FrobLB_Fix_id
import Theorems.hex_ae.hex_dc.Thm_GlobalTheory_SS_FrobSub_Raises_comp
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_97.hex_b5.Thm_GlobalTheory_SS_Translates_Ext_comp
import Theorems.hex_e5.hex_21.Thm_GlobalTheory_SameForm_refl
import Theorems.hex_87.hex_75.Thm_GlobalTheory_SecRingIso_Corresp_comp
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_d0.hex_64.Thm_GlobalTheory_Serre_Lie_map_comp
import Theorems.hex_e9.hex_95.Thm_GlobalTheory_ShFam_Descent_BM_comp
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_d6.hex_33.Thm_GlobalTheory_ShFam_Pad_GenId_Bdd_symm
import Theorems.hex_c2.hex_6b.Thm_GlobalTheory_ShFam_Pad_Guard_SameFlags_refl
import Theorems.hex_8f.hex_29.Thm_GlobalTheory_ShFam_Pad_Pull_Tri_comp
import Theorems.hex_13.hex_b3.Thm_GlobalTheory_ShFam_Pad_Pull_Tri_symm
import Theorems.hex_ec.hex_d2.Thm_GlobalTheory_ShFam_Pad_Pull_Tri_trans
import Theorems.hex_f8.hex_b0.Thm_GlobalTheory_SheafLES_map_comp
import Theorems.hex_c5.hex_cf.Thm_GlobalTheory_SpecialTorsion_Killed_comp
import Theorems.hex_5d.hex_b4.Thm_GlobalTheory_Specialise_Specializes_change
import Theorems.hex_18.hex_14.Thm_GlobalTheory_Specialise_Specializes_comp
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_85.hex_b3.Thm_GlobalTheory_TUniq_Compat_comp
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_39.hex_b2.Thm_GlobalTheory_T_coordinates_matrix_action_free_module
import Theorems.hex_25.hex_fd.Thm_GlobalTheory_T_quotient_matrix_action_coordinates
import Theorems.hex_6f.hex_f9.Thm_GlobalTheory_ThetaAffineGlue_IsMap_comp
import Theorems.hex_4c.hex_4a.Thm_GlobalTheory_ThetaAffineGlue_IsMap_id
import Theorems.hex_7b.hex_0a.Thm_GlobalTheory_ThetaCocycle_PullsBack_comp
import Theorems.hex_57.hex_7a.Thm_GlobalTheory_ThetaDictCompare_SameVal_refl
import Theorems.hex_04.hex_4f.Thm_GlobalTheory_ThetaFn_HasAnConst_act
import Theorems.hex_d2.hex_11.Thm_GlobalTheory_ThetaSpecialise_IsPull_comp
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_96.hex_c1.Thm_GlobalTheory_TrivSubscheme_LocTrivOver_comp
import Theorems.hex_b3.hex_33.Thm_GlobalTheory_TrivSubscheme_TrivOver_comp
import Theorems.hex_ec.hex_60.Thm_GlobalTheory_UT_CoefVal_HV_le
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_61.hex_cb.Thm_GlobalTheory_UU_PullB_refl
import Theorems.hex_0d.hex_0b.Thm_GlobalTheory_UU_RedOnto_Coords_comp
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_21.hex_61.Thm_GlobalTheory_Unif_PolyStep_Rel_comp
import Theorems.hex_66.hex_3a.Thm_GlobalTheory_VB_IsCohSub_comp
import Theorems.hex_97.hex_c0.Thm_GlobalTheory_VB_IsVB_isQuasicoherent
import Theorems.hex_6b.hex_19.Thm_GlobalTheory_VB_Sub_isQuasicoherent
import Theorems.hex_c0.hex_9e.Thm_GlobalTheory_VB_isVB_freeModule_fin
import Theorems.hex_7d.hex_23.Thm_GlobalTheory_Vert_VertDiv_IsIsom_refl
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_bf.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_comp
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_d6.hex_62.Thm_GlobalTheory_ZJ_KerSubgroup_Rel_comp
import Theorems.hex_4f.hex_ed.Thm_GlobalTheory_ZM_NearBuild_FibData_comp
import Theorems.hex_0c.hex_17.Thm_GlobalTheory_ZM_TMap_comp
import Theorems.hex_30.hex_56.Thm_GlobalTheory_ZM_TMap_refl
import Theorems.hex_06.hex_95.Thm_GlobalTheory_ZM_UnivProp_TBy_comp
import Theorems.hex_00.hex_3e.Thm_GlobalTheory_ZV_ActsBy_comp
import Theorems.hex_17.hex_1c.Thm_GlobalTheory_powGr_map_comp
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_02.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_symm
import Theorems.hex_ca.hex_71.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_trans
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_f6.hex_2c.Thm_ReciprocityTheory_L2DbarEstimates_C_mv
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext
import Theorems.hex_69.hex_48.Thm_ReciprocityTheory_L2DbarEstimates_mv
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
open CategoryTheory Limits AlgebraicGeometry IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.DV Formalism.L2.Pj Formalism.L2.Geo
open GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.Vert GlobalTheory.LocM GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4O GlobalTheory.MixedLocalChains GlobalTheory.BundleChernComparison
open GlobalTheory.Twist (resM)
open Formalism.MainNotions.DIV.Cons (intO)
open GlobalTheory.GroupBplus (AffOp)
open GlobalTheory.RingChain (RChain mv baseOf Qt IsFrobLin)
open GlobalTheory.ChainPts.PullHT (pullA)
open GlobalTheory.PerfdLat (piMap)
open scoped TensorProduct Pointwise
open GlobalTheory.ChainPts
open GlobalTheory.ChainDesc
open GlobalTheory GlobalTheory.ChainDesc
namespace GlobalTheory.ChainDesc
theorem _root_.solution : ∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (p : ℕ) [Fact p.Prime] (B : GlobalTheory.Vert.Model O) (Λ : Type) [CommRing Λ] (h o : ℕ) (Lie Om : AM B Λ) (π : Γ(B.X, ⊤)) (γ : ℕ → Γ(B.X, ⊤)) (M : Λ →+* Matrix (Fin h) (Fin h) ℤ) (E : ℕ → B.X.Modules) (ι : ∀ n, E n ⟶ freeModule B.X (Fin h)) (I : Type) (V : I → B.X.Opens) (D : ∀ i, ChainOn p h o Lie Om π γ (V i)), [CharZero O] → IsRootOfP p π (p - 1) → IsLoc M ι V D → ∃ (q l : ℕ → EPres B Λ) (tq : ∀ n, E n ⟶ (q n).mod.V) (tl : ∀ n, E n ⟶ (l n).mod.V), (∀ n ≤ o, IsQuot M (ι n) (baseOn h π) (q n).mod (tq n)) ∧ (∀ n < o, IsQuot M (ι n) (latOf (ι (n + 1))) (l n).mod (tl n)) ∧ ∀ n < o, IsExtA (q (n + 1)).mod (q n).mod (l n).mod := by
  intro O _ _ _ p _ B Λ _ h o Lie Om π γ M E ι I V D _ hπ hL
  obtain ⟨h1, h2, -, hE, hF, -, hM⟩ := hL
  obtain ⟨μ, hμ⟩ := GlobalTheory.T.coordinates_matrix_action_free_module B.X h
  have vbT := GlobalTheory.VB.isVB_freeModule_fin (X := B.X) h
  haveI := vbT.isQuasicoherent
  haveI := fun n => (hE n).1.isQuasicoherent
  haveI := fun n => (hE n).2
  have hρ := fun n (hn : n ≤ o) => exists_action_of_fac (ι n) (μ.comp M) fun a =>
    exists_fac_of_latOf_le _ (ι n) h1 h2 fun i => by
      rintro _ ⟨s, rfl⟩
      have := (hM i a).mem n _ ((hF i n hn).ge ⟨s, rfl⟩)
      rw [hF i n hn] at this
      exact (hμ (M a) (V i) ((ι n).app _ s)) ▸ this
  choose ρ ρadd ρι using hρ
  have ha := fun n (hn : n ≤ o) => exists_fac_of_latOf_le (smulHom (freeModule B.X (Fin h)) π) (ι n) h1 h2 fun i => by
    rw [latOf_smulHom, ← hF i n hn]; exact (D i).base_le n
  choose a ha using ha
  have hb := fun n (hn : n < o) => exists_fac_of_latOf_le (ι (n + 1)) (ι n) h1 h2 fun i => by
    rw [← hF i n hn.le, ← hF i (n + 1) hn]; exact (D i).succ_le n
  choose b hb using hb
  let T : AM B Λ := ⟨freeModule B.X (Fin h), (μ.comp M).toMonoidHom⟩
  let H : ∀ n ≤ o, AM B Λ := fun n hn => ⟨E n, ρ n hn⟩
  have addT : IsAdd T := fun x y => map_add (μ.comp M) x y
  let A : ∀ n hn, T ⟶ H n hn := fun n hn => ⟨a n hn, fun c => by
    change ((μ.comp M) c : freeModule B.X (Fin h) ⟶ _) ≫ a n hn = a n hn ≫ (ρ n hn c : E n ⟶ E n)
    rw [← cancel_mono (ι n), Category.assoc, Category.assoc, ρι, ← Category.assoc (a n hn), ha]
    first | exact (smulHom_comp _ _).symm | exact smulHom_comp _ _⟩
  let Bm : ∀ n (hn : n < o), H (n + 1) hn ⟶ H n hn.le := fun n hn => ⟨b n hn, fun c => by
    change (ρ (n + 1) hn c : E (n + 1) ⟶ _) ≫ b n hn = b n hn ≫ (ρ n hn.le c : E n ⟶ E n)
    rw [← cancel_mono (ι n), Category.assoc, Category.assoc, ρι, ← Category.assoc (b n hn), hb, ρι]⟩
  have iπ := isIso_genRes_map_smulHom_of_root (freeModule B.X (Fin h)) hπ
  have iι : ∀ n ≤ o, IsIso (B.genRes.map (ι n)) := fun n hn => by
    haveI : Mono (B.genRes.map (ι n)) := mono_pullback_map _ _
    haveI : Epi (B.genRes.map (a n hn) ≫ B.genRes.map (ι n)) := by rw [← Functor.map_comp, ha]; infer_instance
    haveI := epi_of_epi (B.genRes.map (a n hn)) (B.genRes.map (ι n))
    exact isIso_of_mono_of_epi _
  have ia : ∀ n hn, IsIso (B.genRes.map (a n hn)) := fun n hn => by
    haveI := iι n hn
    haveI : IsIso (B.genRes.map (a n hn) ≫ B.genRes.map (ι n)) := by rw [← Functor.map_comp, ha]; infer_instance
    exact IsIso.of_isIso_comp_right _ (B.genRes.map (ι n))
  have ib : ∀ n hn, IsIso (B.genRes.map (b n hn)) := fun n hn => by
    haveI := iι n hn.le
    haveI := iι (n + 1) hn
    haveI : IsIso (B.genRes.map (b n hn) ≫ B.genRes.map (ι n)) := by rw [← Functor.map_comp, hb]; infer_instance
    exact IsIso.of_isIso_comp_right _ (B.genRes.map (ι n))
  have act : ∀ n hn (c : Λ) (W : B.X.Opens) (s : Γ(E n, W)),
      crd (ι n) W ((ρ n hn c : E n ⟶ E n).app W s) = mv (RingHom.id _) (M c) (crd (ι n) W s) := fun n hn c W s =>
    (congrArg (fun φ => crd φ W s) (ρι n hn c)).trans (hμ (M c) W ((ι n).app W s))
  let d : EPres B Λ := ⟨h, T, T, addT, addT, vbT, vbT, smulA T π, iπ⟩
  let q' : ∀ n ≤ o, Σ P : EPres B Λ, E n ⟶ P.mod.V := fun n hn =>
    ⟨⟨h, H n hn, T, ρadd n hn, addT, (hE n).1, vbT, A n hn, ia n hn⟩, (cokernel.π (A n hn)).hom⟩
  let l' : ∀ n < o, Σ P : EPres B Λ, E n ⟶ P.mod.V := fun n hn =>
    ⟨⟨h, H n hn.le, H (n + 1) hn, ρadd n hn.le, ρadd (n + 1) hn, (hE n).1, (hE (n + 1)).1, Bm n hn, ib n hn⟩,
      (cokernel.π (Bm n hn)).hom⟩
  obtain ⟨q, hq⟩ : ∃ q : ∀ n, Σ P : EPres B Λ, E n ⟶ P.mod.V, ∀ n hn, q n = q' n hn :=
    ⟨fun n => if hn : n ≤ o then q' n hn else ⟨d, 0⟩, fun n hn => dif_pos hn⟩
  obtain ⟨l, hl⟩ : ∃ l : ∀ n, Σ P : EPres B Λ, E n ⟶ P.mod.V, ∀ n hn, l n = l' n hn :=
    ⟨fun n => if hn : n < o then l' n hn else ⟨d, 0⟩, fun n hn => dif_pos hn⟩
  refine ⟨fun n => (q n).1, fun n => (l n).1, fun n => (q n).2, fun n => (l n).2, fun n hn => ?_, fun n hn => ?_,
    fun n hn => ?_⟩
  · have k := GlobalTheory.T.quotient_matrix_action_coordinates O B Λ h M (H n hn) T (ι n) (A n hn) (act n hn)
    have e : (fun W => latOf ((A n hn).hom ≫ ι n) W) = baseOn h π := funext fun W => by
      rw [← latOf_smulHom, ← ha n hn]
    rw [e] at k
    beta_reduce
    rw [hq n hn]
    exact k
  · have k := GlobalTheory.T.quotient_matrix_action_coordinates O B Λ h M (H n hn.le) (H (n + 1) hn) (ι n) (Bm n hn) (act n hn.le)
    have e : (fun W => latOf ((Bm n hn).hom ≫ ι n) W) = latOf (ι (n + 1)) := funext fun W => by
      rw [← hb n hn]
    rw [e] at k
    beta_reduce
    rw [hl n hn]
    exact k
  · beta_reduce
    rw [hq n hn.le, hq (n + 1) hn, hl n hn]
    haveI : Mono (b n hn ≫ ι n) := by rw [hb]; infer_instance
    haveI : Mono (Bm n hn) := (Action.forget _ Λ).mono_of_mono_map (mono_of_mono (b n hn) (ι n))
    refine ⟨_, shortExact_cokernel_comp (A (n + 1) hn) (Bm n hn), ⟨Iso.refl _⟩, ⟨cokernelIsoOfEq ?_⟩, ⟨Iso.refl _⟩⟩
    apply Action.Hom.ext
    change a (n + 1) hn ≫ b n hn = a n hn.le
    rw [← cancel_mono (ι n), Category.assoc, hb, ha, ha]
end GlobalTheory.ChainDesc
