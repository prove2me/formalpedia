-- Prove2me | solution 1 for GlobalTheory.FlagQ.genericFibre_flagBundle
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T15:34:46.270072+00:00
-- url     : https://prove2.me/submissions/28a8974a-e82a-4cb4-9a46-8e22c00acfc5

import Mathlib
import Definitions.hex_d4.hex_74.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsFlagBundleRankOne
import Definitions.hex_4e.hex_39.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__RegularAlteration_b78583d90351b40e
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_16.hex_50.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ArBirational_e57ed7bed4c64c7a
import Definitions.hex_24.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NormSqColGrLineOfOrthogonal
import Definitions.hex_5a.hex_af.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__MumfordProportionality_1c657ce3df292e7e
import Definitions.hex_8a.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AntisymmEqChernRootsMulRootDiscr
import Definitions.hex_1e.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEqFlagPtOfIsLocalRing
import Definitions.hex_dc.hex_10.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsVarietyFlagRefinementBundleOfGoodModel
import Definitions.hex_c1.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagPtGenMat
import Definitions.hex_87.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagVarietySmoothOverRatStatement
import Definitions.hex_8c.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagVarietyGeometricallyConnectedStatement
import Definitions.hex_8b.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagPullbackLocalFramesStatement
import Definitions.hex_dd.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagParahoricRelativeCriterionStatement
import Definitions.hex_b1.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjectivePointFlagHomStatement
import Definitions.hex_21.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagFrameParahoricAtPointsStatement
import Definitions.hex_3e.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagHomKeepsRadicalStatement
import Definitions.hex_a4.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagFrameBundleHomStatement
import Definitions.hex_fa.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GradedMetricFromFlagFrames
import Definitions.hex_64.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagVarietyCartierRationalModel
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd
import Theorems.hex_b9.hex_84.Thm_Formalism_L2_Host_HChar_IsUnitary_inv
import Theorems.hex_6d.hex_1a.Thm_Formalism_L2_Host_HChar_LevelLe_inv
import Theorems.hex_9d.hex_77.Thm_Formalism_L2_Host_HChar_TrivOn_inv
import Theorems.hex_e5.hex_e8.Thm_Formalism_L2_Host_HChar_UnrAt_inv
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_be.hex_82.Thm_GlobalTheory_AmpleLocal_Gen_loc
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_1d.hex_53.Thm_GlobalTheory_CoordToExt_exists_iso
import Theorems.hex_30.hex_d1.Thm_GlobalTheory_DeRham_IsPolForm_pull
import Theorems.hex_ef.hex_67.Thm_GlobalTheory_Ex_AbPartIso_exists_iso
import Theorems.hex_c9.hex_d5.Thm_GlobalTheory_Ex_AllLevels_exists_iso
import Theorems.hex_d8.hex_2e.Thm_GlobalTheory_FamSpan_exists_iso
import Theorems.hex_41.hex_ed.Thm_GlobalTheory_FlagBundle_Fr_det_ne
import Theorems.hex_55.hex_17.Thm_GlobalTheory_FlagZ_isProjOver_str
import Theorems.hex_5a.hex_b8.Thm_GlobalTheory_FormalExt_exists_iso
import Theorems.hex_74.hex_a4.Thm_GlobalTheory_FormalPoint_IsPointOf_pull
import Theorems.hex_24.hex_06.Thm_GlobalTheory_FrameBiextId_hA
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_17.hex_9b.Thm_GlobalTheory_GeneratorLaw_Rep_inv
import Theorems.hex_17.hex_ce.Thm_GlobalTheory_GenericIso_GenericRel_exists_iso
import Theorems.hex_f2.hex_81.Thm_GlobalTheory_GradedPieces_Diag_symm
import Theorems.hex_57.hex_ab.Thm_GlobalTheory_GroupGlue_MulCompat_inv
import Theorems.hex_22.hex_14.Thm_GlobalTheory_KS_InvHom_pull
import Theorems.hex_a2.hex_2e.Thm_GlobalTheory_KuennethOne_loc
import Theorems.hex_bb.hex_d2.Thm_GlobalTheory_LN_PreUnique_exists_iso
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_95.hex_0b.Thm_GlobalTheory_MapToProj_exists_iso
import Theorems.hex_c7.hex_b9.Thm_GlobalTheory_ModFam_IsLev_pull
import Theorems.hex_b5.hex_44.Thm_GlobalTheory_MulPull_HasGen_inv
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_88.hex_17.Thm_GlobalTheory_PairingLevels_Rep_inv
import Theorems.hex_d1.hex_77.Thm_GlobalTheory_ProjSpace_isProjOver_pullback_snd
import Theorems.hex_21.hex_3a.Thm_GlobalTheory_ProjVar_Var_exists_iso
import Theorems.hex_91.hex_91.Thm_GlobalTheory_Published_FormalAlgebraisation_Morphisms_exists_iso
import Theorems.hex_ac.hex_5b.Thm_GlobalTheory_RelExp_HolAt_inv
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_35.hex_07.Thm_GlobalTheory_SS_ArcInf_Red_inv
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_bd.hex_1d.Thm_GlobalTheory_SS_FrobSub_Raises_pull
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_ee.hex_97.Thm_GlobalTheory_SectionAut_exists_iso
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_21.hex_ff.Thm_GlobalTheory_SpecialAmple_exists_iso
import Theorems.hex_94.hex_df.Thm_GlobalTheory_Specialise_Specializes_inv
import Theorems.hex_c7.hex_97.Thm_GlobalTheory_SymFrame_HasGen_inv
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_4b.hex_eb.Thm_GlobalTheory_T_flag_frame_bundle_hom
import Theorems.hex_03.hex_ec.Thm_GlobalTheory_T_flag_frame_parahoric_at_points
import Theorems.hex_a6.hex_db.Thm_GlobalTheory_T_flag_hom_keeps_radical
import Theorems.hex_7d.hex_de.Thm_GlobalTheory_T_flag_parahoric_relative_criterion
import Theorems.hex_1c.hex_61.Thm_GlobalTheory_T_flag_pullback_local_frames
import Theorems.hex_e7.hex_06.Thm_GlobalTheory_T_flag_variety_geometrically_connected
import Theorems.hex_61.hex_da.Thm_GlobalTheory_T_flag_variety_smooth_over_rat
import Theorems.hex_cf.hex_f4.Thm_GlobalTheory_T_graded_metric_from_flag_frames
import Theorems.hex_7e.hex_b3.Thm_GlobalTheory_T_projective_point_flag_hom
import Theorems.hex_ec.hex_e8.Thm_GlobalTheory_ThetaCompare_Reg_inv
import Theorems.hex_73.hex_55.Thm_GlobalTheory_ThickIso_exists_iso
import Theorems.hex_e0.hex_0f.Thm_GlobalTheory_TopOfFamily_exists_iso
import Theorems.hex_90.hex_26.Thm_GlobalTheory_TorsionLift_Im_pull
import Theorems.hex_e0.hex_ee.Thm_GlobalTheory_TorsionLift_Tp_pull
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_1e.hex_df.Thm_GlobalTheory_TrivSubscheme_TrivOver_triv
import Theorems.hex_04.hex_a9.Thm_GlobalTheory_TwistTop_Refines_pull
import Theorems.hex_8b.hex_48.Thm_GlobalTheory_TwistZero_Triv_inv
import Theorems.hex_9e.hex_35.Thm_GlobalTheory_UT_PhiOrder_Rep_inv
import Theorems.hex_7d.hex_b1.Thm_GlobalTheory_UT_SymFrame_GRep_inv
import Theorems.hex_98.hex_bb.Thm_GlobalTheory_UT_SymFrame_GRep_triv
import Theorems.hex_f5.hex_be.Thm_GlobalTheory_UU_IsWt_inv
import Theorems.hex_a2.hex_06.Thm_GlobalTheory_UU_IsWt_pull
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_VB_IsVB_pullback
import Theorems.hex_22.hex_34.Thm_GlobalTheory_WeightPoint_HasWtGen_inv
import Theorems.hex_5e.hex_47.Thm_GlobalTheory_Weight_IsConj_pull
import Theorems.hex_c6.hex_74.Thm_GlobalTheory_ZH_IsoCone_exists_iso
import Theorems.hex_58.hex_66.Thm_GlobalTheory_ZH_PowSec_Reg_inv
import Theorems.hex_b1.hex_92.Thm_GlobalTheory_ZH_ThetaData_exists_iso
import Theorems.hex_e1.hex_6b.Thm_GlobalTheory_ZH_TorusVal_NormIs_inv
import Theorems.hex_fc.hex_0c.Thm_GlobalTheory_ZM_NearBuild_Den_loc
import Theorems.hex_98.hex_3e.Thm_GlobalTheory_ZM_SFam_exists_iso
import Theorems.hex_75.hex_79.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_LUPf_LowU_inv
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_e1.hex_c9.Thm_ReciprocityTheory_ChartRestriction_G_I2_dim
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_02.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_symm
import Theorems.hex_c1.hex_76.Thm_ReciprocityTheory_L2DbarEstimates_Y_ExponentialProfileBounds_det_ne
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy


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
open NumberField MvPolynomial Filter Topology Formalism.BasicNotions Formalism.MainNotions Formalism.DegreeFormula GlobalTheory.FlagPoly GlobalTheory.Mean4 GlobalTheory.Mean4O GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.CovTest GlobalTheory.Published
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ArInt
open scoped Classical
open CategoryTheory.Limits
namespace GlobalTheory.FlagQ
theorem _root_.solution : ∀ (ι : Type) [Fintype ι] (N : ℕ), ∃ (Y : GlobalTheory.ProjVar.Var ℚ) (j : Y.X ⟶ GlobalTheory.FlagZ.Fl ι N) (gr : ι × Fin N → Y.Dv), IsPullback j Y.str (GlobalTheory.FlagZ.flStr ι N) (spMap (algebraMap ℤ ℚ)) ∧ Y.dim = dimFl ι N ∧ (∀ x, ∃ r, GlobalTheory.Cartier.Presents (gr x) ((GlobalTheory.FlagZ.grLine x).B.pull j) r) ∧ ∃ (X : GlobalTheory.ProjVar.Var ℚ) (E : GlobalTheory.FlagBundle.Fr (GlobalTheory.FlagBundle.ratOf X) (fun _ : ι => N) 0) (E' : GlobalTheory.FlagBundle.Fr (GlobalTheory.FlagBundle.ratOf Y) (fun _ : ι => N) (fun _ : ι => N)) (φ : X.Fn →ₐ[ℚ] Y.Fn) (f : Y.X ⟶ X.X), X.dim = 0 ∧ GlobalTheory.FlagBundle.Refines E E' φ f ∧ GlobalTheory.GoodMetric.IsGraded E' (fun x => gr (x.1, x.2)) := by
  intro ι _ N
  have := GlobalTheory.T.flag_variety_smooth_over_rat ι N
  have := GlobalTheory.T.flag_variety_geometrically_connected ι N
  obtain ⟨Y, e, hd, he⟩ := GlobalTheory.ProjVar.Var.exists_iso (pullback.snd (GlobalTheory.FlagZ.flStr ι N) (spMap (algebraMap ℤ ℚ)))
    (dimFl ι N) (GlobalTheory.ProjSpace.isProjOver_pullback_snd (algebraMap ℤ ℚ) (GlobalTheory.FlagZ.isProjOver_str _ _))
  have hj : IsPullback (e.inv ≫ pullback.fst _ _) Y.str (GlobalTheory.FlagZ.flStr ι N) (spMap (algebraMap ℤ ℚ)) :=
    IsPullback.of_iso_pullback ⟨by rw [Category.assoc, pullback.condition, ← he, Category.assoc, e.inv_hom_id_assoc]⟩ e.symm rfl
      (by rw [Iso.symm_hom, ← he, e.inv_hom_id_assoc])
  let E' : GlobalTheory.FlagBundle.Fr (GlobalTheory.FlagBundle.ratOf Y) (fun _ : ι => N) (fun _ => N) :=
    { S := fun y => {A | GlobalTheory.FlagQ.IsFrame (e.inv ≫ pullback.fst _ _) y A}
      loc := fun y => by
        obtain ⟨U, A, hy, hA⟩ := GlobalTheory.T.flag_pullback_local_frames ι N Y _ hj y
        exact ⟨U, A, hy, fun τ => (hA y hy).1.det_ne τ,
          fun z hz A' => GlobalTheory.T.flag_parahoric_relative_criterion _ A _ A' (hA z hz).1 (hA z hz).2⟩ }
  obtain ⟨gr, hP, hG⟩ := GlobalTheory.T.graded_metric_from_flag_frames ι N Y _ hj E' fun _ _ => Iff.rfl
  obtain ⟨φ, hφ⟩ := GlobalTheory.T.projective_point_flag_hom Y
  exact ⟨Y, _, gr, hj, hd, hP, GlobalTheory.ProjVar.proj ℚ 0, GlobalTheory.FlagQ.triv ι N, E', φ, GlobalTheory.FlagQ.toPt Y, rfl,
    ⟨fun _ => Nat.zero_le _, hφ, fun z A' hA' A hA => GlobalTheory.T.flag_frame_parahoric_at_points ι N Y _ φ hφ z A' hA' A hA, GlobalTheory.T.flag_hom_keeps_radical Y φ hφ,
      GlobalTheory.T.flag_frame_bundle_hom ι N Y _ hj E' (fun _ _ => Iff.rfl) φ hφ⟩, hG⟩
end GlobalTheory.FlagQ
