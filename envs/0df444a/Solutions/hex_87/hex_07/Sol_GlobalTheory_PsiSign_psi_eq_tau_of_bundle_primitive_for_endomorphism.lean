-- Prove2me | solution 1 for GlobalTheory.PsiSign.psi_eq_tau_of_bundle_primitive_for_endomorphism
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T16:43:43.535671+00:00
-- url     : https://prove2.me/submissions/3450b982-0fcb-413e-96c4-49e5a66fcca4

import Mathlib
import Definitions.hex_d9.hex_08.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TateProductRigidificationTrivial
import Definitions.hex_09.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__MumfordConstruction_21e99bcdbc2b8b99
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_2d.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRescalePsiW0
import Definitions.hex_6f.hex_70.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_PsiFunctionEqThetaOfPrimitiveLineBundle
import Definitions.hex_36.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_UnivIdentity
import Definitions.hex_2d.hex_09.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_FrameSqEqOfSymmetricThetaElement
import Definitions.hex_20.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_LinearUniformisationTorsionMapIsLinear
import Definitions.hex_58.hex_48.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsGenMulPullPowUnif
import Definitions.hex_7f.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_UniformisationTorsionIdentificationWithPairing
import Definitions.hex_d2.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsThetaOfField
import Definitions.hex_80.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AllSixAbelianSchemeLawsHold
import Definitions.hex_d3.hex_af.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_GenProd
import Definitions.hex_15.hex_70.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TWFinal
import Definitions.hex_8c.hex_25.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_RepsXSt
import Definitions.hex_f3.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSymmetricThetaElementLevelFourSquareStatement
import Definitions.hex_68.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolarisationBundleSymmetricPullbackOfUniformisatStatement
import Definitions.hex_fa.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymmetrySignsTwoTorsionRelationOfLbIsoStatement
import Definitions.hex_dc.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PsiEqTauFromSignRelationFourTorsionStatement
import Definitions.hex_58.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PsiEqTauOfBundlePrimitiveForEndomorphism
import Theorems.hex_96.hex_bb.Thm_GlobalTheory_PsiSign_sign_eq
import Theorems.hex_00.hex_a5.Thm_GlobalTheory_PsiSign_corr_of_ext
import Theorems.hex_77.hex_17.Thm_GlobalTheory_PsiSign_exists_act
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_19.hex_35.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_sign_eq
import Theorems.hex_c6.hex_5d.Thm_GlobalTheory_AbLaw_Cube_exists_normalised
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_d1.hex_20.Thm_GlobalTheory_AbTriv_exists_normalised
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_d5.hex_48.Thm_GlobalTheory_AnalyticHom_val_mul
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_8b.hex_15.Thm_GlobalTheory_ConstLie_exists_act
import Theorems.hex_8e.hex_e5.Thm_GlobalTheory_Cris_SqExt_val_pull
import Theorems.hex_08.hex_14.Thm_GlobalTheory_EndCalc_exists_act
import Theorems.hex_df.hex_42.Thm_GlobalTheory_FlagBundle_Mat_map_one
import Theorems.hex_33.hex_cd.Thm_GlobalTheory_FlagMod_FlagCover_val_mul
import Theorems.hex_89.hex_37.Thm_GlobalTheory_FlatLine_ConstSec_ext
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_61.hex_76.Thm_GlobalTheory_FullPoint_IsFibre_ext
import Theorems.hex_60.hex_a2.Thm_GlobalTheory_GenericExtend_exists_normalised
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_f2.hex_81.Thm_GlobalTheory_GradedPieces_Diag_symm
import Theorems.hex_7b.hex_34.Thm_GlobalTheory_GradedPieces_Diag_trans
import Theorems.hex_ef.hex_17.Thm_GlobalTheory_Harm_IsPerp_act
import Theorems.hex_26.hex_b0.Thm_GlobalTheory_HeckeTate_IsUnimod_ext
import Theorems.hex_e4.hex_9f.Thm_GlobalTheory_HolGen_val_pull
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_b1.hex_23.Thm_GlobalTheory_LocM_At_GIso_ext
import Theorems.hex_8c.hex_e6.Thm_GlobalTheory_LocM_NatCorr_trans
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_4d.hex_77.Thm_GlobalTheory_NormMulUniv_exists_normalised
import Theorems.hex_b3.hex_30.Thm_GlobalTheory_NormTheta_exists_normalised
import Theorems.hex_83.hex_02.Thm_GlobalTheory_PELPeriod_exists_act
import Theorems.hex_06.hex_32.Thm_GlobalTheory_PeriodPoint_exists_act
import Theorems.hex_b7.hex_a5.Thm_GlobalTheory_PolFan_Subordinate_trans
import Theorems.hex_37.hex_93.Thm_GlobalTheory_PrimCocycle_exists_normalised
import Theorems.hex_a1.hex_49.Thm_GlobalTheory_ProjVar_Var_val_mul
import Theorems.hex_5e.hex_86.Thm_GlobalTheory_PsiRelationDescent_exists_normalised
import Theorems.hex_0b.hex_8a.Thm_GlobalTheory_PsiRescale_exists_normalised
import Theorems.hex_6d.hex_be.Thm_GlobalTheory_PsiScalIn_key
import Theorems.hex_d5.hex_97.Thm_GlobalTheory_PullIso_val_mul
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_c1.hex_24.Thm_GlobalTheory_RigidLinearisation_exists_normalised
import Theorems.hex_37.hex_13.Thm_GlobalTheory_RigidTriv_exists_normalised
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_ac.hex_71.Thm_GlobalTheory_SW_TransComp_key
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_35.hex_d9.Thm_GlobalTheory_T_polarisationBundle_symmetric_pullback_of_uniformisation
import Theorems.hex_fa.hex_f0.Thm_GlobalTheory_T_psi_eq_tau_from_sign_relation_four_torsion
import Theorems.hex_c5.hex_6d.Thm_GlobalTheory_T_symmetry_signs_two_torsion_relation_of_lbIso
import Theorems.hex_1b.hex_5b.Thm_GlobalTheory_ThetaAct_exists_act
import Theorems.hex_04.hex_4f.Thm_GlobalTheory_ThetaFn_HasAnConst_act
import Theorems.hex_cd.hex_98.Thm_GlobalTheory_ThetaReal_NormMul_exists_normalised
import Theorems.hex_fb.hex_78.Thm_GlobalTheory_ThetaSysOfObj_exists_act
import Theorems.hex_2e.hex_49.Thm_GlobalTheory_ToSplit_exists_act
import Theorems.hex_f4.hex_56.Thm_GlobalTheory_TorsionExt_exists_act
import Theorems.hex_25.hex_f4.Thm_GlobalTheory_TorsionIso_torsion_eq
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_84.hex_8c.Thm_GlobalTheory_TranslMove_exists_good_pt
import Theorems.hex_f4.hex_33.Thm_GlobalTheory_UT_PsiPull_exists_normalised
import Theorems.hex_64.hex_fa.Thm_GlobalTheory_UT_PullExp_exists_normalised
import Theorems.hex_65.hex_46.Thm_GlobalTheory_UT_SmallPoint_Ev_mul_pow
import Theorems.hex_b5.hex_29.Thm_GlobalTheory_UT_gt_onto_divisible_kernel
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_36.hex_13.Thm_GlobalTheory_UnitRigidity_exists_normalised
import Theorems.hex_f3.hex_e5.Thm_GlobalTheory_Vanishing_H0_val_pull
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_57.hex_4c.Thm_GlobalTheory_WeightGen_exists_normalised
import Theorems.hex_67.hex_72.Thm_GlobalTheory_WeilExp_val_mul
import Theorems.hex_5f.hex_b5.Thm_GlobalTheory_WeilExp_val_pull
import Theorems.hex_88.hex_40.Thm_GlobalTheory_WtBundle_exists_act
import Theorems.hex_59.hex_51.Thm_GlobalTheory_ZH_GlobalGen_IsSec_mul_pow
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_f3.hex_f9.Thm_GlobalTheory_ZH_RatModel_IsHom_comp_id
import Theorems.hex_67.hex_8c.Thm_GlobalTheory_ZH_RatModel_val_mul
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_9e.hex_8e.Thm_GlobalTheory_firstFiveLaws
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_45.hex_be.Thm_ReciprocityTheory_ChartRestriction_G_FD_BlockIdentityExpansion_key
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_23.hex_8e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_pull
import Theorems.hex_80.hex_bb.Thm_ReciprocityTheory_ChartRestriction_G_I2_DimC_key
import Theorems.hex_02.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_symm
import Theorems.hex_ca.hex_71.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_trans
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UT
noncomputable section
open GlobalTheory GlobalTheory.PsiSign
open GlobalTheory.UT.SymFrame GlobalTheory.UT.PsiPull GlobalTheory.UT.CoefBasic
namespace GlobalTheory.PsiSign
theorem _root_.solution : ∀ (R : Type) [CommRing R] [IsDomain R] [IsLocalRing R], GlobalTheory.Mum.Base R → ∀ (D : DegData R (maximalIdeal R)) (A : PolAV (Sp (FractionRing R))) (G : Over (Sp R)) [GrpObj G] [IsCommMonObj G], IsSemiAbelian G → ∀ U : Unif (maximalIdeal R) D A G, ∀ (O : Type) [CommRing O] [StarRing O] [Module O D.toPre.X] (o : D.toPre.OAct O) (oA : A.OAct O) (oG : RingAct G O), U.toUnifPre.OLinear O o oA oG → (∀ a, LBIso (cubeLB G ![fst G G ≫ oG.act a, snd G G] U.LG.L) (cubeLB G ![fst G G, snd G G ≫ oG.act (star a)] U.LG.L)) → ∀ w : O, w + star w = 1 → LBIso U.LG.L (cubeLB G ![𝟙 G, oG.act w] U.LG.L) → TraceFormTwistIso D.toPre o w := by
  intro R _ _ _ hR D A G _ _ hG U O _ _ _ o oA oG hlin hadj w hw hprim
  have := hR.2
  have hL := GlobalTheory.firstFiveLaws
  have := o.onB.hom w
  have := oA.hom w
  let F := AlgebraicClosure (FractionRing R)
  obtain ⟨u₀, hu₀⟩ := GlobalTheory.T.polarisationBundle_symmetric_pullback_of_uniformisation R _ hR.1 D A G hG U O o oA oG hlin w hprim
  obtain ⟨u, hu, hn⟩ := GlobalTheory.PsiRescale.exists_normalised D.toPre.P.isLB (o.onB.act w) u₀ hu₀
  obtain ⟨σ, hσ, nσ, vσ⟩ := GlobalTheory.T.symmetry_signs_two_torsion_relation_of_lbIso R _ hR.1 D A G hG U O o oA oG hlin w hprim
  obtain ⟨gam, hgam, key⟩ := sign_eq R _ hR.1 D A G hG U F
  refine ⟨u, hu, hn, fun y => corr_of_ext F D.toPre.P.isLB _ _ fun z J hJ => ?_⟩
  obtain ⟨h, hh⟩ := TorusExt.exists_iota (F := F) D.tau_bimult y
  obtain ⟨g, hg⟩ := (gt_onto_divisible_kernel hL R _ hR.1 D F).2.1 4 (by omega) h
  let p : QkPt D.toPre F 4 := ⟨y, g, h, hg, hh⟩
  obtain ⟨f, hf, -⟩ := GlobalTheory.TorsionIso.torsion_eq hL R _ hR.1 D A G hG U F 4 (by omega)
  have hx := (hf p _).2 rfl
  obtain ⟨q, qy, qg, hq⟩ := exists_act R _ hR.1 D A G hG U F O o oA oG hlin hadj 4 (by omega) p _ hx w
  obtain ⟨r, ry, rg, hr⟩ := exists_act R _ hR.1 D A G hG U F O o oA oG hlin hadj 4 (by omega) p _ hx (1 + w)
  obtain ⟨w₀, hw₀⟩ := U.ext
  have h4 : f p ^ 4 = 1 := (hx w₀ hw₀).1
  obtain ⟨JA, hJA⟩ := GlobalTheory.UU.exists_good_pt A.isLB (Z := (TFK (R := R) F).left) z
  have e₁ : (f p ≫ oA.act w) ^ 2 = (f p ^ 2) ≫ oA.act w := by rw [pow_two, pow_two, MonObj.mul_comp]
  have e₂ : (f p ≫ oA.act (1 + w)) ^ 2 = (f p ^ 2) * ((f p ^ 2) ≫ oA.act w) := by
    rw [oA.map_add, oA.map_one, ← e₁, ← mul_pow]
    exact congrArg (· ^ 2) ((MonObj.comp_mul _ _ _).trans (congrArg₂ (· * ·) (Category.comp_id _) rfl))
  have h2 : (f p ^ 2) ^ 2 = 1 := by rw [← pow_mul]; exact h4
  have hv := vσ (TFK (R := R) F) (f p ^ 2) h2 z JA hJA
  rw [← e₂, ← e₁] at hv
  have H := GlobalTheory.T.psi_eq_tau_from_sign_relation_four_torsion R D.toPre F O o w hw u ⟨hu, hn⟩ gam hgam p q r qy ry qg rg z J hJ _ _ _
    (key p _ hx σ hσ nσ z JA J hJA hJ) (key q _ hq σ hσ nσ z JA J hJA hJ) (key r _ hr σ hσ nσ z JA J hJA hJ) hv
  have r₁ : val D.toPre.rigK (jFK (R := R) F) z J = rigV D.toPre (TF (R := R) F).hom z J := val_pull hJ _ _ _
  have r₂ : jFK (R := R) F ≫ D.toPre.xK y = (cP D.toPre (TF (R := R) F) y).left := (Category.assoc _ _ _).symm
  rw [val_mul hJ, val_mul hJ, val_pull hJ, r₁, r₂]
  exact H
end GlobalTheory.PsiSign
