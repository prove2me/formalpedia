-- Prove2me | solution 1 for P2M_GlobalTheory_cechAbPull___fc94930fd6e0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-18T02:51:26.867609+00:00
-- url     : https://prove2.me/submissions/f4c5c49b-c7c1-46f1-a7e4-a1f4b1c52845

import Mathlib
import Definitions.hex_80.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_SortSign
import Definitions.hex_17.hex_74.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FlatHermRootLineDegree
import Definitions.hex_95.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_CechModulesFunctorShortExactOfIsAffineOpen
import Definitions.hex_6d.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CechAbPullApp
import Definitions.hex_39.hex_62.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ModuleCubePullHomTermCommCechDifferentialStatement
import Definitions.hex_fa.hex_71.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CechComparisonDegreeZeroAlternatingPullbackStatement
import Definitions.hex_4c.hex_78.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SchemeCechComparisonNaturalRefinement
import Theorems.hex_ae.hex_95.Thm_P2M_GlobalTheory_Cube_PullHom_cechClass___28d892c4a4e9
import Theorems.hex_58.hex_6b.Thm_Formalism_L2_Pj_FrCov_Rl_map
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_3b.hex_c9.Thm_GlobalTheory_CurveDens_IsCosSq_symm
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_b7.hex_08.Thm_GlobalTheory_FullSpread_GeomAt_push
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_f2.hex_81.Thm_GlobalTheory_GradedPieces_Diag_symm
import Theorems.hex_7b.hex_34.Thm_GlobalTheory_GradedPieces_Diag_trans
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_b2.hex_c6.Thm_GlobalTheory_IsoDesc_Eqns_ker
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_8c.hex_e6.Thm_GlobalTheory_LocM_NatCorr_trans
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_96.hex_17.Thm_GlobalTheory_ModFam_IsLev_push
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_73.hex_af.Thm_GlobalTheory_TorsionSections_SecCond_push
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_21.hex_62.Thm_GlobalTheory_VMetric_IsCInf_map
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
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
import Theorems.hex_6b.hex_88.Thm_ReciprocityTheory_AnForm_R_WData_image
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_02.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_symm
import Theorems.hex_ca.hex_71.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_trans
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Limits TopologicalSpace Opposite
open GlobalTheory.PD
noncomputable section
open GlobalTheory
open SheafPull
namespace GlobalTheory
theorem _root_.solution {T T' : TopCat.{0}} (f : T' ⟶ T) {ι κ : Type} [LinearOrder ι] [LinearOrder κ]
    {V : Opens T} {U : ι → Opens T} {V' : Opens T'} {U' : κ → Opens T'}
    (τ : κ → ι) (hτ : ∀ s : Finset κ, cechOpen V' U' s ≤ (Opens.map f).obj (cechOpen V U (s.image τ)))
    {S₀ : ShortComplex (AbSheaf T)} {S₁ : ShortComplex (AbSheaf T')} (hS₀ : S₀.ShortExact)
    (hS₁ : S₁.ShortExact) (h₀ : CechAcyclic V U S₀.X₁) (h₁ : CechAcyclic V' U' S₁.X₁)
    (ψ : S₀ ⟶ S₁.map (push f)) (n : ℕ)
    (x₃ : LinearMap.ker (Cube.d (cechAbCube S₀.X₃.obj V U) (n + 1)))
    (y₃ : LinearMap.ker (Cube.d (cechAbCube S₁.X₃.obj V' U') (n + 1)))
    (hy : y₃.1 = (cechAbPull f τ hτ (G := S₁.X₃) ψ.τ₃).term (n + 1) x₃.1) :
    ∃ (x₁ : LinearMap.ker (Cube.d (cechAbCube S₀.X₁.obj V U) (n + 1 + 1)))
      (y₁ : LinearMap.ker (Cube.d (cechAbCube S₁.X₁.obj V' U') (n + 1 + 1))),
      y₁.1 = (cechAbPull f τ hτ (G := S₁.X₁) ψ.τ₁).term (n + 1 + 1) x₁.1 ∧
      cechAbδ hS₀ h₀ n (cechClass _ n x₃) = cechClass _ (n + 1) x₁ ∧
      cechAbδ hS₁ h₁ n (cechClass _ n y₃) = cechClass _ (n + 1) y₁ := by
  refine Cube.PullHom.cechClass_δ (S₀ := S₀.map (sheafToPresheaf _ _ ⋙ cechAbCubeFunctor V U))
    (S₁ := S₁.map (sheafToPresheaf _ _ ⋙ cechAbCubeFunctor V' U'))
    (cechAbSheafFunctor_shortExact hS₀ h₀) (cechAbSheafFunctor_shortExact hS₁ h₁)
    (cechAbPull f τ hτ ψ.τ₁) (cechAbPull f τ hτ ψ.τ₂) (cechAbPull f τ hτ ψ.τ₃)
    (fun s x => ?_) (fun s x => ?_) n x₃ y₃ hy
  · let x' : S₀.X₁.obj.obj (op (cechOpen V U (s.image τ))) := x
    have e₁ : ψ.τ₂.hom.app (op (cechOpen V U (s.image τ)))
        (S₀.f.hom.app (op (cechOpen V U (s.image τ))) x') =
        S₁.f.hom.app (op ((Opens.map f).obj (cechOpen V U (s.image τ))))
          (ψ.τ₁.hom.app (op (cechOpen V U (s.image τ))) x') :=
      ConcreteCategory.congr_hom
        (congrArg (fun g => g.hom.app (op (cechOpen V U (s.image τ)))) ψ.comm₁₂) x' |>.symm
    have e₂ := ConcreteCategory.congr_hom (S₁.f.hom.naturality (homOfLE (hτ s)).op)
      (ψ.τ₁.hom.app (op (cechOpen V U (s.image τ))) x')
    exact (congrArg (fun z => S₁.X₂.obj.map (homOfLE (hτ s)).op z) e₁).trans e₂.symm
  · let x' : S₀.X₂.obj.obj (op (cechOpen V U (s.image τ))) := x
    have e₁ : ψ.τ₃.hom.app (op (cechOpen V U (s.image τ)))
        (S₀.g.hom.app (op (cechOpen V U (s.image τ))) x') =
        S₁.g.hom.app (op ((Opens.map f).obj (cechOpen V U (s.image τ))))
          (ψ.τ₂.hom.app (op (cechOpen V U (s.image τ))) x') :=
      ConcreteCategory.congr_hom
        (congrArg (fun g => g.hom.app (op (cechOpen V U (s.image τ)))) ψ.comm₂₃) x' |>.symm
    have e₂ := ConcreteCategory.congr_hom (S₁.g.hom.naturality (homOfLE (hτ s)).op)
      (ψ.τ₂.hom.app (op (cechOpen V U (s.image τ))) x')
    exact (congrArg (fun z => S₁.X₃.obj.map (homOfLE (hτ s)).op z) e₁).trans e₂.symm
end GlobalTheory
