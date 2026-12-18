-- Prove2me | solution 1 for GlobalTheory.TwoLat.Gen.vanishOn_of_regFlagged
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-18T00:59:13.502964+00:00
-- url     : https://prove2.me/submissions/fb54736d-1de0-4f15-b106-77f6e11acbf6

import Mathlib
import Definitions.hex_34.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RegFlagged
import Definitions.hex_b3.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithmeticCurveSubbundleCover
import Definitions.hex_18.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFlagBundleProjVectorBundle
import Definitions.hex_47.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsArithVarOfInt
import Definitions.hex_d4.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagBundleBaseChangeArithVariety
import Definitions.hex_40.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharZeroResidueFieldGenericPoint
import Definitions.hex_21.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SwapIdentityFromRegularBase
import Definitions.hex_86.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFlagBundlePullFlag
import Definitions.hex_ab.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NontrivialIsomClassInt
import Definitions.hex_8b.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VanishingEverywhereOfRegularAlteration
import Theorems.hex_11.hex_b4.Thm_GlobalTheory_TwoLat_Gen_compat_ofIso
import Theorems.hex_fa.hex_4a.Thm_GlobalTheory_TwoLat_Gen_compat_of_le
import Theorems.hex_2d.hex_75.Thm_GlobalTheory_TwoLat_Gen_exists_cov_regFlagged
import Theorems.hex_45.hex_7c.Thm_GlobalTheory_TwoLat_Gen_exists_common_cov
import Theorems.hex_59.hex_3a.Thm_GlobalTheory_TwoLat_Gen_isCov_pullback_fst
import Theorems.hex_d3.hex_4d.Thm_GlobalTheory_TwoLat_Gen_isoHom_pull
import Theorems.hex_78.hex_39.Thm_GlobalTheory_TwoLat_Gen_isIsometry_sqIso
import Theorems.hex_80.hex_d5.Thm_GlobalTheory_TwoLat_Gen_isometric_sq
import Theorems.hex_c9.hex_7f.Thm_GlobalTheory_TwoLat_Gen_isometric_grLB_pull_ofIso
import Theorems.hex_98.hex_74.Thm_GlobalTheory_TwoLat_Gen_vanish_of_cov
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd
import Theorems.hex_b9.hex_84.Thm_Formalism_L2_Host_HChar_IsUnitary_inv
import Theorems.hex_6d.hex_1a.Thm_Formalism_L2_Host_HChar_LevelLe_inv
import Theorems.hex_9d.hex_77.Thm_Formalism_L2_Host_HChar_TrivOn_inv
import Theorems.hex_e5.hex_e8.Thm_Formalism_L2_Host_HChar_UnrAt_inv
import Theorems.hex_58.hex_6b.Thm_Formalism_L2_Pj_FrCov_Rl_map
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_a3.hex_a1.Thm_GlobalTheory_AugCot_map_comp
import Theorems.hex_c4.hex_c3.Thm_GlobalTheory_Conormal_map_comp
import Theorems.hex_3b.hex_c9.Thm_GlobalTheory_CurveDens_IsCosSq_symm
import Theorems.hex_30.hex_d1.Thm_GlobalTheory_DeRham_IsPolForm_pull
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_61.hex_1b.Thm_GlobalTheory_FlagBaseChange_isFlagBundle_pullFlag
import Theorems.hex_66.hex_42.Thm_GlobalTheory_FlagChain_Le_trans
import Theorems.hex_0b.hex_df.Thm_GlobalTheory_FlagChain_Same_trans
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_74.hex_a4.Thm_GlobalTheory_FormalPoint_IsPointOf_pull
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_17.hex_9b.Thm_GlobalTheory_GeneratorLaw_Rep_inv
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_f2.hex_81.Thm_GlobalTheory_GradedPieces_Diag_symm
import Theorems.hex_7b.hex_34.Thm_GlobalTheory_GradedPieces_Diag_trans
import Theorems.hex_57.hex_ab.Thm_GlobalTheory_GroupGlue_MulCompat_inv
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_21.hex_f3.Thm_GlobalTheory_IsometryPullback_isIsometry_pull
import Theorems.hex_87.hex_a9.Thm_GlobalTheory_IsometryPullback_isIsometry_trans
import Theorems.hex_22.hex_14.Thm_GlobalTheory_KS_InvHom_pull
import Theorems.hex_8c.hex_e6.Thm_GlobalTheory_LocM_NatCorr_trans
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_c7.hex_b9.Thm_GlobalTheory_ModFam_IsLev_pull
import Theorems.hex_27.hex_e5.Thm_GlobalTheory_ModelSum_map_comp
import Theorems.hex_b5.hex_44.Thm_GlobalTheory_MulPull_HasGen_inv
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_88.hex_17.Thm_GlobalTheory_PairingLevels_Rep_inv
import Theorems.hex_6d.hex_be.Thm_GlobalTheory_PsiScalIn_key
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_ac.hex_5b.Thm_GlobalTheory_RelExp_HolAt_inv
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_35.hex_07.Thm_GlobalTheory_SS_ArcInf_Red_inv
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_bd.hex_1d.Thm_GlobalTheory_SS_FrobSub_Raises_pull
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_ac.hex_71.Thm_GlobalTheory_SW_TransComp_key
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_d0.hex_64.Thm_GlobalTheory_Serre_Lie_map_comp
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_13.hex_b3.Thm_GlobalTheory_ShFam_Pad_Pull_Tri_symm
import Theorems.hex_ec.hex_d2.Thm_GlobalTheory_ShFam_Pad_Pull_Tri_trans
import Theorems.hex_f8.hex_b0.Thm_GlobalTheory_SheafLES_map_comp
import Theorems.hex_5d.hex_b4.Thm_GlobalTheory_Specialise_Specializes_change
import Theorems.hex_94.hex_df.Thm_GlobalTheory_Specialise_Specializes_inv
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_c7.hex_97.Thm_GlobalTheory_SymFrame_HasGen_inv
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_ec.hex_e8.Thm_GlobalTheory_ThetaCompare_Reg_inv
import Theorems.hex_90.hex_26.Thm_GlobalTheory_TorsionLift_Im_pull
import Theorems.hex_e0.hex_ee.Thm_GlobalTheory_TorsionLift_Tp_pull
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_04.hex_a9.Thm_GlobalTheory_TwistTop_Refines_pull
import Theorems.hex_8b.hex_48.Thm_GlobalTheory_TwistZero_Triv_inv
import Theorems.hex_9e.hex_35.Thm_GlobalTheory_UT_PhiOrder_Rep_inv
import Theorems.hex_7d.hex_b1.Thm_GlobalTheory_UT_SymFrame_GRep_inv
import Theorems.hex_f5.hex_be.Thm_GlobalTheory_UU_IsWt_inv
import Theorems.hex_a2.hex_06.Thm_GlobalTheory_UU_IsWt_pull
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_d4.hex_a1.Thm_GlobalTheory_VB_IsFrame_isVB
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_VB_IsVB_pullback
import Theorems.hex_21.hex_62.Thm_GlobalTheory_VMetric_IsCInf_map
import Theorems.hex_14.hex_7c.Thm_GlobalTheory_Vert_Flag_Adjacent_symm
import Theorems.hex_df.hex_81.Thm_GlobalTheory_Vert_Flag_SameStep_symm
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_2f.hex_45.Thm_GlobalTheory_WeightFamily_Reading_Isometric_ofIso
import Theorems.hex_22.hex_34.Thm_GlobalTheory_WeightPoint_HasWtGen_inv
import Theorems.hex_5e.hex_47.Thm_GlobalTheory_Weight_IsConj_pull
import Theorems.hex_65.hex_2c.Thm_GlobalTheory_Weight_StrictPos_ofIso
import Theorems.hex_58.hex_66.Thm_GlobalTheory_ZH_PowSec_Reg_inv
import Theorems.hex_e1.hex_6b.Thm_GlobalTheory_ZH_TorusVal_NormIs_inv
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_17.hex_1c.Thm_GlobalTheory_powGr_map_comp
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_75.hex_79.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_LUPf_LowU_inv
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_45.hex_be.Thm_ReciprocityTheory_ChartRestriction_G_FD_BlockIdentityExpansion_key
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_80.hex_bb.Thm_ReciprocityTheory_ChartRestriction_G_I2_DimC_key
import Theorems.hex_02.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_symm
import Theorems.hex_ca.hex_71.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField MvPolynomial CategoryTheory AlgebraicGeometry Limits
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.ArInt GlobalTheory.VB GlobalTheory.CovTest GlobalTheory.FlagChain
open GlobalTheory GlobalTheory.TwoLat GlobalTheory.TwoLat.Gen
namespace GlobalTheory.TwoLat.Gen
theorem _root_.solution : GlobalTheory.CovTop.Hypotheses2 → GlobalTheory.Published.RegularAlteration → VanishOn RegFlagged →
    VanishOn fun _ _ _ _ _ _ => True := by
  intro hP hR hV k _ B Y X _ _ _ q π ρ p w n e hq hπ hρ ι _ E E' r h h' H H' u hu _ fl hfl fl' hc
  subst w
  obtain ⟨B₁, g, _, hg, hreg⟩ := exists_cov_regFlagged hR hq u (fun a => (h a).isVB) fun a => (h' a).isVB
  obtain ⟨_, hf⟩ := isCov_pullback_fst hq hπ hg (fun a => (h a).isVB) hfl
  obtain ⟨Z, _, t₁, t₂, et, h₁, h₂⟩ := exists_common_cov hπ hρ hf
  have w₁ : pullback.fst π g ≫ π ≫ q = pullback.snd π g ≫ g ≫ q := pullback.condition_assoc q
  have w₂ : t₂ ≫ pullback.snd π g ≫ g ≫ q = t₁ ≫ ρ ≫ π ≫ q := by rw [← w₁, reassoc_of% et]
  let ε : Scheme.Modules.pullback π ⋙ Scheme.Modules.pullback ρ ⋙ Scheme.Modules.pullback t₁ ≅
      (Scheme.Modules.pullback g ⋙ Scheme.Modules.pullback (pullback.snd π g)) ⋙ Scheme.Modules.pullback t₂ :=
    Functor.isoWhiskerLeft _ (sqIso et) ≪≫
      Functor.isoWhiskerRight (sqIso pullback.condition) (Scheme.Modules.pullback t₂)
  have key := hV k B₁ (pullback π g) Z (g ≫ q) (pullback.snd π g) t₂ _ w₂ n e hg.1 (w₁ ▸ hf.1) (w₁ ▸ h₂) ι _ _ r
    (fun a => (h a).pull g rfl) (fun a => (h' a).pull g rfl) (fun a => (H a).pull g rfl) (fun a => (H' a).pull g rfl)
    _ (fun a => isoHom_pull (hu a) g rfl) hreg _ (FlagBaseChange.isFlagBundle_pullFlag B Y B₁ π g ι E r fl hfl)
    (fun a => ((fl' a).pull t₁).ofIso (ε.app (E' a))) fun a => by
      refine compat_of_le (compat_ofIso ((hc a).pull t₁) (ε.app (E a)) (ε.app (E' a)) (ε.hom.naturality (u a)).symm)
        fun i => ?_
      refine ⟨(sqIso et).inv.app ((fl a).F i), ?_⟩
      change _ ≫ (Scheme.Modules.pullback ρ ⋙ Scheme.Modules.pullback t₁).map ((fl a).ι i) ≫ (sqIso et).hom.app _ ≫
          (Scheme.Modules.pullback t₂).map ((sqIso pullback.condition).hom.app (E a)) =
        (Scheme.Modules.pullback t₂).map ((Scheme.Modules.pullback (pullback.fst π g)).map ((fl a).ι i) ≫
          (sqIso pullback.condition).hom.app (E a))
      rw [NatTrans.naturality_assoc, Iso.inv_hom_id_app_assoc, Functor.map_comp]
      rfl
  refine vanish_of_cov hP.p4 hρ.1 h₁ (fun z => ?_) (fun z => ?_) key
  · exact (isometric_sq et _ rfl w₁ rfl w₂).trans ((isometric_grLB_pull_ofIso _ _ w₁
      (isIsometry_sqIso pullback.condition (h z.1) rfl rfl w₁ rfl) (fl z.1) z.2).pull t₂ w₂)
  · exact isometric_grLB_pull_ofIso _ _ rfl (IsometryPullback.isIsometry_trans
      (isIsometry_sqIso et ((h' z.1).pull π rfl) rfl w₁ rfl w₂)
      (IsometryPullback.isIsometry_pull (isIsometry_sqIso pullback.condition (h' z.1) rfl rfl w₁ rfl) t₂ w₂)) (fl' z.1) z.2
end GlobalTheory.TwoLat.Gen
