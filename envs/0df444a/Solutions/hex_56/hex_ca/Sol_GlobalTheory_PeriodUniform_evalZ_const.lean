-- Prove2me | solution 1 for GlobalTheory.PeriodUniform.evalZ_const
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-17T23:55:14.288495+00:00
-- url     : https://prove2.me/submissions/7fce7448-e1c6-484d-aafb-aad1b6e7869e

import Mathlib
import Definitions.hex_a4.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TraitOrdOfTraitOrdPt
import Definitions.hex_44.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsDvrExtensionEtale
import Definitions.hex_82.hex_17.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BoundaryEtaleStalkUnif
import Definitions.hex_ed.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BoundaryEtaleStalkFormsStatement
import Definitions.hex_04.hex_16.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeightOnePrimeEtaleStalkComapStatement
import Definitions.hex_d9.hex_86.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GenericPointInOpenOfEtale
import Definitions.hex_8c.hex_03.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EtaleCompletionOfDimOneNormal
import Definitions.hex_1a.hex_33.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsMemAssociatedOfMapEq
import Definitions.hex_d9.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsMonomialLevelFormDvr
import Definitions.hex_23.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ConeConditionsProduct
import Definitions.hex_ea.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_RegVert
import Definitions.hex_88.hex_43.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeightComapFlatHeightOneStatement
import Definitions.hex_0f.hex_69.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CodimOneGenerizationStalkStatement
import Definitions.hex_42.hex_20.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StalkSpecializesCompatRingMapStatement
import Definitions.hex_06.hex_25.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DvrMapOfCodimOnePrimeStatement
import Definitions.hex_b6.hex_75.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalConeRegularPoint
import Theorems.hex_05.hex_7b.Thm_GlobalTheory_PeriodUniform_associated_of_map_maximalIdeal
import Theorems.hex_d9.hex_f6.Thm_GlobalTheory_PeriodUniform_eq_of_formAt
import Theorems.hex_e1.hex_e9.Thm_GlobalTheory_PeriodUniform_evalZ_compl
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_89.hex_1a.Thm_GlobalTheory_AbLaw_CechOne_IsCocycle_swap
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_d0.hex_a1.Thm_GlobalTheory_AbelianExp_HolOn_comp
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_df.hex_da.Thm_GlobalTheory_CdvrExt_cdvr_of_isEtaleCompletion
import Theorems.hex_08.hex_66.Thm_GlobalTheory_ChartCentre_exists_surjective_formAt
import Theorems.hex_77.hex_1d.Thm_GlobalTheory_ComplexPointsGroup_IsContFamily_comp
import Theorems.hex_50.hex_22.Thm_GlobalTheory_DedekindExt_Agree_comp
import Theorems.hex_b3.hex_d5.Thm_GlobalTheory_Degen_FormalEmb_Rel_comp
import Theorems.hex_c3.hex_5d.Thm_GlobalTheory_DiffVanish_comap
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_64.hex_11.Thm_GlobalTheory_DivDescent_isNoetherianRing_stalk
import Theorems.hex_4d.hex_69.Thm_GlobalTheory_DominatesStalk_comap
import Theorems.hex_3a.hex_b0.Thm_GlobalTheory_Ex_RealAt_comp
import Theorems.hex_28.hex_c8.Thm_GlobalTheory_FamRep_IsTM_comp
import Theorems.hex_98.hex_9b.Thm_GlobalTheory_FamRep_IsTM_congr
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_a7.hex_09.Thm_GlobalTheory_FormalPoint_HasCoords_comp
import Theorems.hex_cf.hex_b9.Thm_GlobalTheory_FormalValue_HasCoords_comp
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_01.hex_78.Thm_GlobalTheory_FrameFinite_Det_comp
import Theorems.hex_61.hex_76.Thm_GlobalTheory_FullPoint_IsFibre_ext
import Theorems.hex_03.hex_b9.Thm_GlobalTheory_GenFibre_range_jK_subset_range_j
import Theorems.hex_e9.hex_d2.Thm_GlobalTheory_GenSystem_Rel_comp
import Theorems.hex_a9.hex_1d.Thm_GlobalTheory_GeneratorFunctor_Pt_congr
import Theorems.hex_5e.hex_a3.Thm_GlobalTheory_GeneratorLaw_Rep_congr
import Theorems.hex_6e.hex_97.Thm_GlobalTheory_GenericFreeness_HasBasisAway_comap
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_26.hex_b0.Thm_GlobalTheory_HeckeTate_IsUnimod_ext
import Theorems.hex_84.hex_95.Thm_GlobalTheory_HolHom_HolAt_comp
import Theorems.hex_25.hex_f7.Thm_GlobalTheory_HolHom_IsDerivAt_comp
import Theorems.hex_e0.hex_2d.Thm_GlobalTheory_IntegralExpansion_SecIsMul_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_d4.hex_fc.Thm_GlobalTheory_IsAlgebraicIn_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_e0.hex_0a.Thm_GlobalTheory_IsPolynomialFunction_comp
import Theorems.hex_e0.hex_3d.Thm_GlobalTheory_IsRigFrame_comp
import Theorems.hex_eb.hex_6f.Thm_GlobalTheory_IsSymplecticBasisOfType_swap
import Theorems.hex_9f.hex_b1.Thm_GlobalTheory_IsSymplecticBasis_swap
import Theorems.hex_90.hex_96.Thm_GlobalTheory_IsSymplecticFamily_swap
import Theorems.hex_e1.hex_6e.Thm_GlobalTheory_KTrivSpread_TrivAlong_comp
import Theorems.hex_92.hex_eb.Thm_GlobalTheory_LevCover_ClopenCond_congr
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_e2.hex_15.Thm_GlobalTheory_LevQuot_SemiTwist_comp
import Theorems.hex_25.hex_17.Thm_GlobalTheory_LevelTheta_Above_comp
import Theorems.hex_f2.hex_97.Thm_GlobalTheory_LocLift_IsExp_comp
import Theorems.hex_b1.hex_23.Thm_GlobalTheory_LocM_At_GIso_ext
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_f3.hex_a9.Thm_GlobalTheory_MapToProj_Propor_comp
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_d7.hex_1b.Thm_GlobalTheory_MonPeriods_exists_isMonomial_levelOne
import Theorems.hex_47.hex_ac.Thm_GlobalTheory_OneBasis_ModelBasis_mem_maximalIdeal
import Theorems.hex_5a.hex_d8.Thm_GlobalTheory_PairingLevels_Rep_congr
import Theorems.hex_ed.hex_b0.Thm_GlobalTheory_PerfectPairing_Val_comp
import Theorems.hex_d9.hex_02.Thm_GlobalTheory_Points_PtsOver_map_map
import Theorems.hex_b7.hex_e8.Thm_GlobalTheory_PolFan_IsCone_comp
import Theorems.hex_93.hex_6e.Thm_GlobalTheory_PolFan_IsFine_comp
import Theorems.hex_53.hex_87.Thm_GlobalTheory_PowUnif_IsHolFamily_comp
import Theorems.hex_4f.hex_7f.Thm_GlobalTheory_PureType_IsHomFamily_comp
import Theorems.hex_55.hex_91.Thm_GlobalTheory_RelExp_HolAt_comp
import Theorems.hex_a5.hex_aa.Thm_GlobalTheory_RelExp_HolAt_congr
import Theorems.hex_cf.hex_35.Thm_GlobalTheory_RepUniq_Frame_comp
import Theorems.hex_6d.hex_ab.Thm_GlobalTheory_RepUniq_Same_comp
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_1f.hex_25.Thm_GlobalTheory_RigidGeneric_Pulls_comp
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_a8.hex_d7.Thm_GlobalTheory_SS_FrobLB_Fix_comp
import Theorems.hex_ae.hex_dc.Thm_GlobalTheory_SS_FrobSub_Raises_comp
import Theorems.hex_97.hex_b5.Thm_GlobalTheory_SS_Translates_Ext_comp
import Theorems.hex_87.hex_75.Thm_GlobalTheory_SecRingIso_Corresp_comp
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_c5.hex_cf.Thm_GlobalTheory_SpecialTorsion_Killed_comp
import Theorems.hex_5d.hex_b4.Thm_GlobalTheory_Specialise_Specializes_change
import Theorems.hex_18.hex_14.Thm_GlobalTheory_Specialise_Specializes_comp
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_b3.hex_85.Thm_GlobalTheory_SqZero_IsAway_swap
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_85.hex_b3.Thm_GlobalTheory_TUniq_Compat_comp
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_8e.hex_aa.Thm_GlobalTheory_T_boundary_etale_stalk_forms
import Theorems.hex_36.hex_86.Thm_GlobalTheory_T_codim_one_generization_stalk
import Theorems.hex_fb.hex_0d.Thm_GlobalTheory_T_dvr_map_of_codim_one_prime
import Theorems.hex_b3.hex_c2.Thm_GlobalTheory_T_height_comap_flat_height_one
import Theorems.hex_c5.hex_5a.Thm_GlobalTheory_T_height_one_prime_etale_stalk_comap
import Theorems.hex_7c.hex_a7.Thm_GlobalTheory_T_stalk_specializes_compat_ring_map
import Theorems.hex_6f.hex_f9.Thm_GlobalTheory_ThetaAffineGlue_IsMap_comp
import Theorems.hex_7b.hex_0a.Thm_GlobalTheory_ThetaCocycle_PullsBack_comp
import Theorems.hex_11.hex_ca.Thm_GlobalTheory_ThetaCompare_Reg_congr
import Theorems.hex_d2.hex_11.Thm_GlobalTheory_ThetaSpecialise_IsPull_comp
import Theorems.hex_d1.hex_13.Thm_GlobalTheory_Toroidal_mem_levelForms
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_27.hex_f6.Thm_GlobalTheory_TraitLift_exists_ringHom_lift_of_isEtaleCompletion
import Theorems.hex_20.hex_c1.Thm_GlobalTheory_TraitOrder_comp
import Theorems.hex_96.hex_c1.Thm_GlobalTheory_TrivSubscheme_LocTrivOver_comp
import Theorems.hex_b3.hex_33.Thm_GlobalTheory_TrivSubscheme_TrivOver_comp
import Theorems.hex_a7.hex_ad.Thm_GlobalTheory_TwistZero_Triv_congr
import Theorems.hex_21.hex_88.Thm_GlobalTheory_UT_CoefField_HE_congr
import Theorems.hex_92.hex_2d.Thm_GlobalTheory_UT_CoefVal_HV_congr
import Theorems.hex_d8.hex_30.Thm_GlobalTheory_UT_SymFrame_GRep_congr
import Theorems.hex_39.hex_a4.Thm_GlobalTheory_UT_SymFrame_GRep_out
import Theorems.hex_71.hex_08.Thm_GlobalTheory_UU_BoxSec_Rep_congr
import Theorems.hex_29.hex_d1.Thm_GlobalTheory_UU_BoxSec_Rep_out
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_0d.hex_0b.Thm_GlobalTheory_UU_RedOnto_Coords_comp
import Theorems.hex_9a.hex_8a.Thm_GlobalTheory_UnifPullRig_CompatAlong_stalk
import Theorems.hex_98.hex_ae.Thm_GlobalTheory_UnifPullRig_RigAlong_stalk
import Theorems.hex_21.hex_61.Thm_GlobalTheory_Unif_PolyStep_Rel_comp
import Theorems.hex_66.hex_3a.Thm_GlobalTheory_VB_IsCohSub_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_5c.hex_68.Thm_GlobalTheory_WeilMul_CommV_congr
import Theorems.hex_bf.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_comp
import Theorems.hex_10.hex_32.Thm_GlobalTheory_ZH_TwSec_Cob_congr
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_d6.hex_62.Thm_GlobalTheory_ZJ_KerSubgroup_Rel_comp
import Theorems.hex_4f.hex_ed.Thm_GlobalTheory_ZM_NearBuild_FibData_comp
import Theorems.hex_0c.hex_17.Thm_GlobalTheory_ZM_TMap_comp
import Theorems.hex_06.hex_95.Thm_GlobalTheory_ZM_UnivProp_TBy_comp
import Theorems.hex_00.hex_3e.Thm_GlobalTheory_ZV_ActsBy_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_96.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_congr
import Theorems.hex_e4.hex_61.Thm_ReciprocityTheory_ChartRestriction_G_Out_InhTate_map_map
import Theorems.hex_4a.hex_4a.Thm_ReciprocityTheory_ChartRestriction_G_T0_regVert_valuationRing
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext
import Theorems.hex_fb.hex_fe.Thm_Reformulated_AutPerF_AcrisZero_map_map
import Theorems.hex_80.hex_66.Thm_Reformulated_AutPerF_Acris_map_map
import Theorems.hex_05.hex_9b.Thm_Reformulated_AutPerF_AinfInv_map_map
import Theorems.hex_8e.hex_96.Thm_Reformulated_AutPerF_Ainf_map_map
import Theorems.hex_0e.hex_c4.Thm_Reformulated_AutPerF_BcrisPlus_map_map
import Theorems.hex_79.hex_f6.Thm_Reformulated_AutPerF_Bcris_map_map
import Theorems.hex_fb.hex_8f.Thm_Reformulated_AutPerF_BdR_map_map
import Theorems.hex_93.hex_55.Thm_Reformulated_AutPerF_Bst_map_map
import Theorems.hex_3c.hex_9b.Thm_Reformulated_AutPerF_PFlat_map_map
import Theorems.hex_82.hex_bd.Thm_Reformulated_AutPerF_Tilt_map_map
import Theorems.hex_d8.hex_d6.Thm_Reformulated_AutPerF_tateModule_map_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField IsLocalRing TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R Formalism.L2.Pj
open GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.TorRef GlobalTheory.Cartier
open GlobalTheory GlobalTheory.PeriodUniform
namespace GlobalTheory.PeriodUniform
theorem _root_.solution : ∀ {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H} {Xo : Moduli D l} {c : Coeff l} (Z : GMod Xo c) (Cn : ∀ (X : Type) [AddCommGroup X] [Module (𝓞 E) X] [Module.Finite (𝓞 E) X] (m : ℕ), (Fin m → LinearMap.BilinForm ℤ X) → Prop) (φ : InvFun (𝓞 E)), HasCones Cn Z → ∀ {R : Type} [CommRing R] [IsDomain R] [IsLocalRing R] (ξ : Sp R ⟶ Z.X) (t : SAB H (Sp R)) (_ : SABMap t Z.t ξ) (P : PELUnif (maximalIdeal R) t), IsCN R → IsEtaleCompletion (Scheme.stalkClosedPointTo ξ).hom → ((residue R).comp (Scheme.stalkClosedPointTo ξ).hom).FormallyUnramified → P.TorsionIso → ∀ q : Ideal (Z.X.presheaf.stalk (ξ (closedPoint R))), q ≠ ⊥ → ∃ cq : ℝ, ∀ (Q : Ideal R) [Q.IsPrime], Q.height = 1 → Q.comap (Scheme.stalkClosedPointTo ξ).hom = q → ∀ (W : Type) [CommRing W] [IsDomain W] [IsLocalRing W], CDvr W → ∀ ϖ : W, Irreducible ϖ → ∀ g : R →+* W, Function.Injective g → (∀ r, r ∉ Q → IsUnit (g r)) → (∃ π ∈ Q, Associated (g π) ϖ) → ∀ be : LinearMap.BilinForm ℤ P.D.toPre.X, (∀ y z, be y z = be z y) → FormAt P.D.toPre g ϖ be → φ.evalZ be = cq := by
  intro E _ _ _ H D l Xo c Z Cn φ hC R _ _ _ ξ t mξ P hCN hEt hFU hTI q hq
  classical
  by_cases hex : ∃ (Q : Ideal R) (_ : Q.IsPrime), Q.height = 1 ∧ Q.comap (Scheme.stalkClosedPointTo ξ).hom = q
  swap
  · exact ⟨0, fun Q _ hQ1 hQq => (hex ⟨Q, inferInstance, hQ1, hQq⟩).elim⟩
  obtain ⟨Q₀, _, hQ₀1, hQ₀q⟩ := hex
  haveI : IsDomain (Z.X.presheaf.stalk (ξ (closedPoint R))) := (Z.normal _).1
  haveI : q.IsPrime := by rw [← hQ₀q]; infer_instance
  have hq1 : q.height = 1 := by
    rw [← hQ₀q]
    exact GlobalTheory.T.height_comap_flat_height_one _ hEt.1 Q₀ hQ₀1 (by rw [hQ₀q]; exact hq)
  obtain ⟨z, hs, hdim, hmax, hpt⟩ := GlobalTheory.T.codim_one_generization_stalk Z.X ξ q hq1
  obtain ⟨Rz, _, _, _, ξz, tz, mz, Pz, m, γ, hCNz, hz, hEtz, hFUz, hTIz, -, -⟩ := hC z
  subst hz
  haveI : IsDomain (Z.X.presheaf.stalk (ξz (closedPoint Rz))) := (Z.normal _).1
  haveI : IsIntegrallyClosed (Z.X.presheaf.stalk (ξz (closedPoint Rz))) := (Z.normal _).2
  haveI := GlobalTheory.DivDescent.isNoetherianRing_stalk Z (ξz (closedPoint Rz))
  have hWz : CDvr Rz := GlobalTheory.CdvrExt.cdvr_of_isEtaleCompletion _ hdim hEtz hCNz
  haveI : IsDiscreteValuationRing Rz := hWz.1
  obtain ⟨ϖz, hϖz⟩ := IsDiscreteValuationRing.exists_irreducible Rz
  have hrange := GlobalTheory.GenFibre.range_jK_subset_range_j Z ξz hEtz
  obtain ⟨Bz, hBz, hmon⟩ := GlobalTheory.MonPeriods.exists_isMonomial_levelOne hWz ϖz hϖz tz Pz
  refine ⟨φ.evalZ Bz, fun Q _ hQ1 hQq W _ _ _ hW ϖ hϖ g hinj hunit hπ be hbe hfa => ?_⟩
  haveI : IsDiscreteValuationRing W := hW.1
  have hCN' := hCN
  obtain ⟨hNo, hIC, -, -⟩ := hCN'
  have hQ0 : Q ≠ ⊥ := fun e => by rw [e, Ideal.height_bot] at hQ1; exact zero_ne_one hQ1
  have hdvr : IsDiscreteValuationRing (Localization.AtPrime Q) :=
    ((IsDiscreteValuationRing.TFAE (Localization.AtPrime Q)
      (IsLocalization.AtPrime.not_isField R hQ0 _)).out 0 1).2 (ReciprocityTheory.ChartRestriction.G.T0.regVert_valuationRing Q hQ1)
  have hU := GlobalTheory.T.height_one_prime_etale_stalk_comap Z ξ hCN hEt hFU Q hQ1 (by rw [hQq]; exact hq)
  obtain ⟨hWm, hWc⟩ := GlobalTheory.T.dvr_map_of_codim_one_prime _ Q hdvr hU ϖ hϖ
    ((IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).1 hϖ) g hunit hπ
  rw [hQq] at hWm
  have hχ : (spMap g ≫ ξ) (closedPoint W) = ξz (closedPoint Rz) :=
    hpt W g (by rw [← Ideal.comap_comap, hWc, hQq])
  have hzz : (spMap g ≫ ξ) (closedPoint W) ⤳ ξz (closedPoint Rz) := by rw [hχ]
  let ψ : Z.X.presheaf.stalk (ξz (closedPoint Rz)) →+* W :=
    (Scheme.stalkClosedPointTo (spMap g ≫ ξ)).hom.comp (Z.X.presheaf.stalkSpecializes hzz).hom
  have hψs : ∀ a, ψ ((Z.X.presheaf.stalkSpecializes hs).hom a) = g ((Scheme.stalkClosedPointTo ξ).hom a) := by
    intro a
    change (Scheme.stalkClosedPointTo (spMap g ≫ ξ)).hom ((Z.X.presheaf.stalkSpecializes hzz).hom
      ((Z.X.presheaf.stalkSpecializes hs).hom a)) = _
    rw [← CommRingCat.comp_apply (Z.X.presheaf.stalkSpecializes hs) (Z.X.presheaf.stalkSpecializes hzz) a,
      TopCat.Presheaf.stalkSpecializes_comp]
    exact GlobalTheory.T.stalk_specializes_compat_ring_map Z.X ξ g _ a
  have hψm : (maximalIdeal _).map ψ = maximalIdeal W := by
    rw [← hmax, Ideal.map_map, ← hWm]
    congr 1
    ext a
    exact hψs a
  haveI : IsLocalHom ψ := ⟨fun a ha => by
    by_contra hna
    have : ψ a ∈ maximalIdeal W := hψm ▸ Ideal.mem_map_of_mem ψ ((mem_maximalIdeal a).2 hna)
    exact (mem_maximalIdeal _).1 this ha⟩
  obtain ⟨W', _, _, _, ι, gz, hW', hι, hc⟩ := GlobalTheory.TraitLift.exists_ringHom_lift_of_isEtaleCompletion
    (Scheme.stalkClosedPointTo ξz).hom ψ hCNz hEtz hFUz hW inferInstance
  have hass : Associated (gz ϖz) (ι ϖ) := associated_of_map_maximalIdeal _ ψ ι gz ϖz ϖ hEtz.2.1
    ((IsDiscreteValuationRing.irreducible_iff_uniformizer ϖz).1 hϖz) hψm
    ((IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).1 hϖ) hc
  have hirr : Irreducible (gz ϖz) := hass.symm.irreducible (hι ϖ hϖ)
  have hcomp : ∀ a, (ι.comp g) ((Scheme.stalkClosedPointTo ξ).hom a) =
      gz ((Scheme.stalkClosedPointTo ξz).hom ((Z.X.presheaf.stalkSpecializes hs).hom a)) := by
    intro a
    rw [← RingHom.comp_apply gz, hc, RingHom.comp_apply ι ψ, hψs]
    rfl
  obtain ⟨e, he, hfe⟩ : ∃ (e : P.D.toPre.X →ₗ[𝓞 E] Pz.D.toPre.X), Function.Surjective e ∧
      FormAt P.D.toPre (ι.comp g) (gz ϖz)
        (Bz.compl₁₂ e.toAddMonoidHom.toIntLinearMap e.toAddMonoidHom.toIntLinearMap) := by
    by_cases hxz : ξz (closedPoint Rz) = ξ (closedPoint R)
    · exact GlobalTheory.ChartCentre.exists_surjective_formAt Z ξ t mξ P hCN hEt hFU hTI Rz hWz ϖz hϖz ξz tz mz Pz hrange
        Bz hBz hmon hs hxz W' gz (ι.comp g) hW' hirr hcomp
    · exact GlobalTheory.T.boundary_etale_stalk_forms Z ξ t mξ P hCN hEt hFU hTI Rz hWz ϖz hϖz ξz tz mz Pz hrange Bz hBz hmon hs hxz hdim W' gz
        (ι.comp g) hW' hirr hcomp
  have hsymz : ∀ y z, Bz y z = Bz z y := ((mem_levelForms).1 hBz).1
  have heq := eq_of_formAt P.D.toPre g ι ϖ (gz ϖz) hirr hass.symm be _ hbe (fun y z => hsymz _ _) hfa hfe
  rw [heq]
  exact evalZ_compl φ e he Bz
end GlobalTheory.PeriodUniform
