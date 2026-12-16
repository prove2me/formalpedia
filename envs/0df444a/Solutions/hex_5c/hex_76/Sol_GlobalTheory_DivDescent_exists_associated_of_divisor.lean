-- Prove2me | solution 1 for GlobalTheory.DivDescent.exists_associated_of_divisor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T15:01:29.742714+00:00
-- url     : https://prove2.me/submissions/dc18be25-1166-4fe0-a624-09fe8fb71969

import Mathlib
import Definitions.hex_a4.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TraitOrdOfTraitOrdPt
import Definitions.hex_8c.hex_03.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EtaleCompletionOfDimOneNormal
import Definitions.hex_1d.hex_13.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_MemRangeOfForallHeightEqOneOfIsReflexive
import Definitions.hex_1a.hex_33.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsMemAssociatedOfMapEq
import Definitions.hex_8d.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FlatMapColonIdealStatement
import Definitions.hex_30.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FlatPrincipalHeightOneStatement
import Definitions.hex_51.hex_76.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalConeFormRegularStatement
import Definitions.hex_fb.hex_18.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalConeFormOrderStatement
import Definitions.hex_7f.hex_87.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalFormsRegularInCone
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_d0.hex_a1.Thm_GlobalTheory_AbelianExp_HolOn_comp
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_e3.hex_ff.Thm_GlobalTheory_AffineThickening_Lifts_mul_zero
import Theorems.hex_be.hex_82.Thm_GlobalTheory_AmpleLocal_Gen_loc
import Theorems.hex_77.hex_1d.Thm_GlobalTheory_ComplexPointsGroup_IsContFamily_comp
import Theorems.hex_50.hex_22.Thm_GlobalTheory_DedekindExt_Agree_comp
import Theorems.hex_b3.hex_d5.Thm_GlobalTheory_Degen_FormalEmb_Rel_comp
import Theorems.hex_c3.hex_5d.Thm_GlobalTheory_DiffVanish_comap
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_fc.hex_fc.Thm_GlobalTheory_DivDescent_exists_mem_associated_of_map_eq
import Theorems.hex_4d.hex_69.Thm_GlobalTheory_DominatesStalk_comap
import Theorems.hex_3a.hex_b0.Thm_GlobalTheory_Ex_RealAt_comp
import Theorems.hex_28.hex_c8.Thm_GlobalTheory_FamRep_IsTM_comp
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_a7.hex_09.Thm_GlobalTheory_FormalPoint_HasCoords_comp
import Theorems.hex_cf.hex_b9.Thm_GlobalTheory_FormalValue_HasCoords_comp
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_01.hex_78.Thm_GlobalTheory_FrameFinite_Det_comp
import Theorems.hex_61.hex_76.Thm_GlobalTheory_FullPoint_IsFibre_ext
import Theorems.hex_e9.hex_d2.Thm_GlobalTheory_GenSystem_Rel_comp
import Theorems.hex_6e.hex_97.Thm_GlobalTheory_GenericFreeness_HasBasisAway_comap
import Theorems.hex_26.hex_b0.Thm_GlobalTheory_HeckeTate_IsUnimod_ext
import Theorems.hex_84.hex_95.Thm_GlobalTheory_HolHom_HolAt_comp
import Theorems.hex_25.hex_f7.Thm_GlobalTheory_HolHom_IsDerivAt_comp
import Theorems.hex_e0.hex_2d.Thm_GlobalTheory_IntegralExpansion_SecIsMul_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_d4.hex_fc.Thm_GlobalTheory_IsAlgebraicIn_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_e0.hex_0a.Thm_GlobalTheory_IsPolynomialFunction_comp
import Theorems.hex_e0.hex_3d.Thm_GlobalTheory_IsRigFrame_comp
import Theorems.hex_e1.hex_6e.Thm_GlobalTheory_KTrivSpread_TrivAlong_comp
import Theorems.hex_a2.hex_2e.Thm_GlobalTheory_KuennethOne_loc
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_e2.hex_15.Thm_GlobalTheory_LevQuot_SemiTwist_comp
import Theorems.hex_25.hex_17.Thm_GlobalTheory_LevelTheta_Above_comp
import Theorems.hex_f2.hex_97.Thm_GlobalTheory_LocLift_IsExp_comp
import Theorems.hex_b1.hex_23.Thm_GlobalTheory_LocM_At_GIso_ext
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_f3.hex_a9.Thm_GlobalTheory_MapToProj_Propor_comp
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_47.hex_ac.Thm_GlobalTheory_OneBasis_ModelBasis_mem_maximalIdeal
import Theorems.hex_ed.hex_b0.Thm_GlobalTheory_PerfectPairing_Val_comp
import Theorems.hex_b7.hex_e8.Thm_GlobalTheory_PolFan_IsCone_comp
import Theorems.hex_93.hex_6e.Thm_GlobalTheory_PolFan_IsFine_comp
import Theorems.hex_53.hex_87.Thm_GlobalTheory_PowUnif_IsHolFamily_comp
import Theorems.hex_4f.hex_7f.Thm_GlobalTheory_PureType_IsHomFamily_comp
import Theorems.hex_55.hex_91.Thm_GlobalTheory_RelExp_HolAt_comp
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
import Theorems.hex_18.hex_14.Thm_GlobalTheory_Specialise_Specializes_comp
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_85.hex_b3.Thm_GlobalTheory_TUniq_Compat_comp
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_21.hex_83.Thm_GlobalTheory_T_flat_map_colon_ideal
import Theorems.hex_72.hex_cb.Thm_GlobalTheory_T_flat_principal_height_one
import Theorems.hex_6f.hex_f9.Thm_GlobalTheory_ThetaAffineGlue_IsMap_comp
import Theorems.hex_7b.hex_0a.Thm_GlobalTheory_ThetaCocycle_PullsBack_comp
import Theorems.hex_d2.hex_11.Thm_GlobalTheory_ThetaSpecialise_IsPull_comp
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_20.hex_c1.Thm_GlobalTheory_TraitOrder_comp
import Theorems.hex_96.hex_c1.Thm_GlobalTheory_TrivSubscheme_LocTrivOver_comp
import Theorems.hex_b3.hex_33.Thm_GlobalTheory_TrivSubscheme_TrivOver_comp
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_0d.hex_0b.Thm_GlobalTheory_UU_RedOnto_Coords_comp
import Theorems.hex_21.hex_61.Thm_GlobalTheory_Unif_PolyStep_Rel_comp
import Theorems.hex_66.hex_3a.Thm_GlobalTheory_VB_IsCohSub_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_bf.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_comp
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_d6.hex_62.Thm_GlobalTheory_ZJ_KerSubgroup_Rel_comp
import Theorems.hex_fc.hex_0c.Thm_GlobalTheory_ZM_NearBuild_Den_loc
import Theorems.hex_4f.hex_ed.Thm_GlobalTheory_ZM_NearBuild_FibData_comp
import Theorems.hex_0c.hex_17.Thm_GlobalTheory_ZM_TMap_comp
import Theorems.hex_06.hex_95.Thm_GlobalTheory_ZM_UnivProp_TBy_comp
import Theorems.hex_00.hex_3e.Thm_GlobalTheory_ZV_ActsBy_comp
import Theorems.hex_d2.hex_b0.Thm_GlobalTheory_dvd_of_forall_height_eq_one
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext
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
open AlgebraicGeometry CategoryTheory Limits NumberField IsLocalRing TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R Formalism.L2.Pj
open GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.TorRef GlobalTheory.Cartier
open GlobalTheory GlobalTheory.DivDescent
namespace GlobalTheory.DivDescent
theorem _root_.solution {A R : Type} [CommRing A] [IsDomain A] [IsLocalRing A] [IsNoetherianRing A]
    [CommRing R] [IsDomain R] [IsLocalRing R] [IsNoetherianRing R] [IsIntegrallyClosed R] (φ : A →+* R)
    (hφ : φ.Flat) (hloc : IsLocalHom φ) (h : R) (hh : h ≠ 0)
    (h1 : ∀ (Q : Ideal R) [Q.IsPrime], Q.height = 1 → Q.comap φ = ⊥ → h ∉ Q)
    (h2 : ∀ q : Ideal A, q ≠ ⊥ → ∃ n : ℕ, ∀ (Q : Ideal R) [Q.IsPrime], Q.height = 1 → Q.comap φ = q →
      (Ideal.span {h}).map (algebraMap R (Localization.AtPrime Q)) =
        (q ^ n).map ((algebraMap R (Localization.AtPrime Q)).comp φ)) :
    ∃ a : A, Associated (φ a) h := by
  have loc := GlobalTheory.T.flat_principal_height_one φ hφ hloc h hh h1 h2
  by_cases hu : IsUnit h
  · exact ⟨1, by rw [map_one]; exact (associated_one_iff_isUnit.mpr hu).symm⟩
  have hhm : Ideal.span {h} ≤ maximalIdeal R := by
    rw [Ideal.span_singleton_le_iff_mem, mem_maximalIdeal, mem_nonunits_iff]; exact hu
  obtain ⟨Q, hQmin, -⟩ := Ideal.exists_minimalPrimes_le hhm
  haveI hQp : Q.IsPrime := hQmin.1.1
  have hhQ : h ∈ Q := (Ideal.span_singleton_le_iff_mem Q).mp hQmin.1.2
  have hQ1 : Q.height = 1 := by
    refine le_antisymm (Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes _ Q hQmin) ?_
    rw [ENat.one_le_iff_ne_zero, Ne, Ideal.height_eq_zero_iff_eq_bot]
    rintro rfl
    exact hh ((Ideal.mem_bot).mp hhQ)
  obtain ⟨d, hdJ, s0, hs0, hds⟩ := loc Q hQ1
  have hd0 : φ d ≠ 0 := by
    intro hd
    rw [hd, zero_dvd_iff] at hds
    exact (mul_ne_zero (fun hs : s0 = 0 => hs0 (by rw [hs]; exact Q.zero_mem)) hh) hds
  obtain ⟨c, hc⟩ := hdJ
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hc
    exact hd0 hc
  set J : Ideal A := (Ideal.span {h}).comap φ with hJ
  set K : Ideal A := (Ideal.span {d}).colon J with hK
  set J' : Ideal A := (Ideal.span {d}).colon K with hJ'
  have hKm : K.map φ = Ideal.span {c} := by
    rw [hK, GlobalTheory.T.flat_map_colon_ideal φ hφ, Ideal.map_span, Set.image_singleton]
    ext y
    rw [Submodule.mem_colon, Ideal.mem_span_singleton]
    constructor
    · intro hy
      apply GlobalTheory.dvd_of_forall_height_eq_one hc0
      intro P _ hP1 _
      obtain ⟨a, ⟨v, hv⟩, s, hsP, t, ht⟩ := loc P hP1
      have haJ : a ∈ J := by rw [hJ, Ideal.mem_comap, Ideal.mem_span_singleton]; exact ⟨v, hv⟩
      have hy' := hy (φ a) (Ideal.mem_map_of_mem φ haJ)
      rw [smul_eq_mul, Ideal.mem_span_singleton] at hy'
      obtain ⟨u, hu'⟩ := hy'
      refine ⟨s, hsP, u * t, ?_⟩
      apply mul_left_cancel₀ hh
      calc h * (s * y) = y * (s * h) := by ring
        _ = y * φ a * t := by rw [ht]; ring
        _ = φ d * u * t := by rw [hu']
        _ = h * (c * (u * t)) := by rw [hc]; ring
    · rintro ⟨w, rfl⟩ z hz
      have hz' : z ∈ Ideal.span {h} := Ideal.map_comap_le hz
      obtain ⟨v, rfl⟩ := Ideal.mem_span_singleton.mp hz'
      rw [smul_eq_mul, Ideal.mem_span_singleton, hc]
      exact ⟨w * v, by ring⟩
  have hJ'm : J'.map φ = Ideal.span {h} := by
    rw [hJ', GlobalTheory.T.flat_map_colon_ideal φ hφ, Ideal.map_span, Set.image_singleton, hKm]
    ext y
    rw [Submodule.mem_colon, Ideal.mem_span_singleton]
    constructor
    · intro hy
      have hyc := hy c (Ideal.mem_span_singleton_self c)
      rw [smul_eq_mul, Ideal.mem_span_singleton, hc] at hyc
      obtain ⟨k, hk⟩ := hyc
      exact ⟨k, mul_right_cancel₀ hc0 (by rw [hk]; ring)⟩
    · rintro ⟨k, rfl⟩ z hz
      obtain ⟨w, rfl⟩ := Ideal.mem_span_singleton.mp hz
      rw [smul_eq_mul, Ideal.mem_span_singleton, hc]
      exact ⟨k * w, by ring⟩
  obtain ⟨a, -, ha⟩ := exists_mem_associated_of_map_eq φ J' hh hJ'm
  exact ⟨a, ha⟩
end GlobalTheory.DivDescent
