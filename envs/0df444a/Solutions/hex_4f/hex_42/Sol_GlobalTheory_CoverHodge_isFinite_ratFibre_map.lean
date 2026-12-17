-- Prove2me | solution 1 for GlobalTheory.CoverHodge.isFinite_ratFibre_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T07:48:54.269022+00:00
-- url     : https://prove2.me/submissions/abf72009-7f2d-4257-8b5b-b73bdf630383

import Mathlib
import Definitions.hex_d4.hex_74.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsFlagBundleRankOne
import Definitions.hex_4e.hex_39.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__RegularAlteration_b78583d90351b40e
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_0c.hex_a3.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsL2OnDiagonalOfIsL2Metric_5bf3b6f86442b8ac
import Definitions.hex_06.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsHodgeCh2Omega
import Definitions.hex_df.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRegularCoverOfAlteration
import Definitions.hex_20.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFlagModelOfIsIsometry
import Definitions.hex_fd.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FirstChernIntegralEqDegree
import Definitions.hex_bd.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalDegreePullbackFinite
import Definitions.hex_0c.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalFibreProjectiveCurve
import Definitions.hex_e1.hex_5c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_DimSplitPf
import Definitions.hex_c2.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RegularCoverDegreeOmega
import Theorems.hex_14.hex_28.Thm_Formalism_L2_Col_GSD_Iso_dim_eq
import Theorems.hex_a1.hex_cc.Thm_Formalism_L2_DIV_IsAbsIrrChar_isIntegral
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd
import Theorems.hex_58.hex_6b.Thm_Formalism_L2_Pj_FrCov_Rl_map
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_aa.hex_29.Thm_GlobalTheory_AHWeil_dim_eq
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_6d.hex_f1.Thm_GlobalTheory_DvrModel_isIntegral
import Theorems.hex_8e.hex_66.Thm_GlobalTheory_EndData_map_fst
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_c4.hex_97.Thm_GlobalTheory_FrameBiextId_hX
import Theorems.hex_11.hex_64.Thm_GlobalTheory_Frames_Model_FrameRing_injective
import Theorems.hex_3d.hex_ae.Thm_GlobalTheory_IsAffineQuotient_isIntegral
import Theorems.hex_ba.hex_fa.Thm_GlobalTheory_IsArithVar_isNoetherian
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_d5.hex_bd.Thm_GlobalTheory_IsCoaction_injective
import Theorems.hex_db.hex_e4.Thm_GlobalTheory_LocLift_HasForm_of_comp
import Theorems.hex_e1.hex_03.Thm_GlobalTheory_LocLift_dim_eq
import Theorems.hex_a3.hex_0d.Thm_GlobalTheory_MulSplit_Descends_injective
import Theorems.hex_03.hex_23.Thm_GlobalTheory_PolFan_IsCone_injective
import Theorems.hex_62.hex_52.Thm_GlobalTheory_PosBaseChange_dim_eq
import Theorems.hex_dd.hex_4e.Thm_GlobalTheory_ProjBlowup_Proportional_of_comp
import Theorems.hex_a4.hex_03.Thm_GlobalTheory_ProperCurve_exists_ne_genericPoint
import Theorems.hex_68.hex_43.Thm_GlobalTheory_ProperCurve_isClosed_singleton
import Theorems.hex_5e.hex_ab.Thm_GlobalTheory_ProperCurve_locallyQuasiFinite_of_ne
import Theorems.hex_95.hex_9f.Thm_GlobalTheory_Published_SemiAbelianHomExtension_generic
import Theorems.hex_85.hex_82.Thm_GlobalTheory_RatDegZeros_flat_fst
import Theorems.hex_5c.hex_09.Thm_GlobalTheory_RatFibreDeg_apply_genericPoint_of_flat
import Theorems.hex_15.hex_93.Thm_GlobalTheory_RatFibreDeg_flat_fst
import Theorems.hex_e1.hex_de.Thm_GlobalTheory_RatFibreDeg_isPreimmersion_fst
import Theorems.hex_80.hex_53.Thm_GlobalTheory_Retract_isIntegral
import Theorems.hex_59.hex_4d.Thm_GlobalTheory_SchemeWords_injective
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_d5.hex_1b.Thm_GlobalTheory_SemiAbTorsionCount_dim_eq
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_b3.hex_7d.Thm_GlobalTheory_T_rational_fibre_projective_curve
import Theorems.hex_12.hex_9a.Thm_GlobalTheory_TripleGlue_DensePart_generic
import Theorems.hex_00.hex_00.Thm_GlobalTheory_UU_PreU_dim_eq
import Theorems.hex_92.hex_d8.Thm_GlobalTheory_UU_TorusCompat_of_comp
import Theorems.hex_fe.hex_f5.Thm_GlobalTheory_UnifCompare_injective
import Theorems.hex_82.hex_71.Thm_GlobalTheory_VB_IsProjCurve_isNoetherian
import Theorems.hex_77.hex_98.Thm_GlobalTheory_VB_IsProjCurve_isProperCurve
import Theorems.hex_53.hex_5f.Thm_GlobalTheory_VB_IsProperCurve_isNoetherian
import Theorems.hex_98.hex_65.Thm_GlobalTheory_VB_IsSplitBy_injective
import Theorems.hex_21.hex_62.Thm_GlobalTheory_VMetric_IsCInf_map
import Theorems.hex_9d.hex_02.Thm_GlobalTheory_ZH_FormCount_dim_eq
import Theorems.hex_75.hex_d1.Thm_GlobalTheory_ZH_RatModel_isNoetherian
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_a9.hex_72.Thm_GlobalTheory_ratFibre_map_fst
import Theorems.hex_8f.hex_56.Thm_GlobalTheory_ratFibre_map_snd
import Theorems.hex_5f.hex_43.Thm_GlobalTheory_ratFibre_strHom_eq
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_cf.hex_29.Thm_P2M_GlobalTheory_exists_algEquiv_pi_henselianLocalRing__cbd881570b99
import Theorems.hex_92.hex_2d.Thm_P2M_GlobalTheory_exists_baseChange_injective_of_dense__4624a04d1828
import Theorems.hex_84.hex_07.Thm_P2M_GlobalTheory_exists_baseChange_surjective_of_dense__a932f7bbd364
import Theorems.hex_ee.hex_18.Thm_P2M_GlobalTheory_exists_etale_lift_of_etale__a24e3223580a
import Theorems.hex_25.hex_b4.Thm_P2M_GlobalTheory_exists_etale_lift_of_isSeparable__dcb8f7dde308
import Theorems.hex_b7.hex_f0.Thm_P2M_GlobalTheory_exists_free_tensor_of_isUnit__5f2cbf569555
import Theorems.hex_64.hex_cf.Thm_P2M_GlobalTheory_exists_pow_smul_mem_range_of_surjective_baseChange__8fa7102229f8
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_53.hex_30.Thm_P2M_GlobalTheory_generic_freeness__a4725f454720
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068
import Theorems.hex_6d.hex_36.Thm_P2M_ReciprocityTheory_L2DbarEstimates_Y_grow__0127ce8a0150
import Theorems.hex_33.hex_45.Thm_P2M_UpperTheory_Reformulated_B_CommonMajorizingLattice_majLattice_common__06b6d465f20d
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_e7.hex_d0.Thm_P2M_UpperTheory_Reformulated_B_Qe3b_measurePreserving_swapPi__572dad87e320
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_74.hex_a5.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux11__5b656cfe231c
import Theorems.hex_41.hex_2a.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux12__47cd1097fb73
import Theorems.hex_77.hex_58.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux1__46bcffb5dcdc
import Theorems.hex_d7.hex_9d.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux2__390a7bbeff16
import Theorems.hex_ef.hex_74.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux3__73b85d5b6fef
import Theorems.hex_5a.hex_a6.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_laurent_T_neg_one_mul_T_one__cb89f582ff5e
import Theorems.hex_44.hex_17.Thm_ReciprocityTheory_AnForm_R_WData_isEmbedding
import Theorems.hex_36.hex_13.Thm_ReciprocityTheory_L2DbarEstimates_C_reg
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
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.VB GlobalTheory.CxPts
open GlobalTheory GlobalTheory.CoverHodge
open GlobalTheory.RatFibreDeg
namespace GlobalTheory.CoverHodge
theorem _root_.solution {k : Type} [CommRing k] {X : Scheme.{0}} {p : X ⟶ Sp k}
    [IsIntegral X] (hX : IsArithVar p 1) (C : RegCover p) : IsFinite (ratFibre.map p C.ρ) := by
  have hY : IsArithVar (C.ρ ≫ p) 1 := C.reg.toIsArithVar
  have cX := GlobalTheory.T.rational_fibre_projective_curve k X p hX
  have cY := GlobalTheory.T.rational_fibre_projective_curve k C.Y (C.ρ ≫ p) hY
  have := cX.isIntegral
  have := cY.isIntegral
  have hPX : IsProper (ratFibre.snd p) :=
    ratFibre.strHom_eq p ▸ (isProper_and_exists_isAmpleLB_of_isProjOver cX.isProjOver).1
  have hPY : IsProper (ratFibre.snd (C.ρ ≫ p)) :=
    ratFibre.strHom_eq (C.ρ ≫ p) ▸ (isProper_and_exists_isAmpleLB_of_isProjOver cY.isProjOver).1
  have : IsProper (ratFibre.map p C.ρ ≫ ratFibre.snd p) := by rw [ratFibre.map_snd]; exact hPY
  have : IsProper (ratFibre.map p C.ρ) := .of_comp _ (ratFibre.snd p)
  have := cY.isProperCurve.isNoetherian
  have := flat_fst p
  have := flat_fst (C.ρ ≫ p)
  have := isPreimmersion_fst p
  have e := ratFibre.map_fst p C.ρ
  have gX := apply_genericPoint_of_flat (ratFibre.fst p)
  have gY := apply_genericPoint_of_flat (ratFibre.fst (C.ρ ≫ p))
  have hg : ratFibre.map p C.ρ (genericPoint _) = genericPoint _ := by
    refine (ratFibre.fst p).isEmbedding.injective ?_
    rw [← Scheme.Hom.comp_apply, e, Scheme.Hom.comp_apply, gY, C.generic, gX]
  obtain ⟨x₀, hx₀⟩ := ProperCurve.exists_ne_genericPoint cY.dim_eq
  have : LocallyQuasiFinite (ratFibre.map p C.ρ) :=
    ProperCurve.locallyQuasiFinite_of_ne cY.dim_eq _ (x₀ := x₀) (by
      rw [hg]
      intro he
      have hc : IsClosed ({genericPoint (ratFibre p)} : Set (ratFibre p)) := by
        rw [← he, ← Set.image_singleton]
        exact (ratFibre.map p C.ρ).isClosedMap _ (ProperCurve.isClosed_singleton cY.dim_eq hx₀)
      obtain ⟨y, hy⟩ := ProperCurve.exists_ne_genericPoint cX.dim_eq
      exact hy ((genericPoint_specializes y).mem_closed hc (Set.mem_singleton _)))
  exact IsFinite.of_isProper_of_locallyQuasiFinite _
end GlobalTheory.CoverHodge
