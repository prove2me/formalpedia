-- Prove2me | solution 1 for GlobalTheory.RelExp.exists_exp_along_disc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-09T18:41:49.486797+00:00
-- url     : https://prove2.me/submissions/0487fd58-cd96-4263-af60-9ee18108b4f0

import Mathlib
import Definitions.hex_9b.hex_09.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MonoSpMapRingOfIntegersAlt
import Definitions.hex_7b.hex_83.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsRelativeExpOfParts
import Definitions.hex_01.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsSemiAbelianExponentialAlongDisc
import Theorems.hex_29.hex_39.Thm_GlobalTheory_RelExp_exists_relative_exp_of_smooth
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_1e.hex_13.Thm_GlobalTheory_AbelianExp_HolOn_analyticAt
import Theorems.hex_d0.hex_a1.Thm_GlobalTheory_AbelianExp_HolOn_comp
import Theorems.hex_77.hex_1d.Thm_GlobalTheory_ComplexPointsGroup_IsContFamily_comp
import Theorems.hex_50.hex_22.Thm_GlobalTheory_DedekindExt_Agree_comp
import Theorems.hex_b3.hex_d5.Thm_GlobalTheory_Degen_FormalEmb_Rel_comp
import Theorems.hex_3a.hex_b0.Thm_GlobalTheory_Ex_RealAt_comp
import Theorems.hex_28.hex_c8.Thm_GlobalTheory_FamRep_IsTM_comp
import Theorems.hex_a3.hex_21.Thm_GlobalTheory_FiniteCoh_pi
import Theorems.hex_a7.hex_09.Thm_GlobalTheory_FormalPoint_HasCoords_comp
import Theorems.hex_cf.hex_b9.Thm_GlobalTheory_FormalValue_HasCoords_comp
import Theorems.hex_01.hex_78.Thm_GlobalTheory_FrameFinite_Det_comp
import Theorems.hex_e9.hex_d2.Thm_GlobalTheory_GenSystem_Rel_comp
import Theorems.hex_47.hex_30.Thm_GlobalTheory_GenericIso_GenericRel_comm
import Theorems.hex_61.hex_19.Thm_GlobalTheory_HasQExpansion_tendsto
import Theorems.hex_84.hex_95.Thm_GlobalTheory_HolHom_HolAt_comp
import Theorems.hex_25.hex_f7.Thm_GlobalTheory_HolHom_IsDerivAt_comp
import Theorems.hex_03.hex_87.Thm_GlobalTheory_HolHom_isHolTo_of_holAt
import Theorems.hex_e0.hex_2d.Thm_GlobalTheory_IntegralExpansion_SecIsMul_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_d4.hex_fc.Thm_GlobalTheory_IsAlgebraicIn_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_3f.hex_9c.Thm_GlobalTheory_IsGradedMap_pi
import Theorems.hex_e0.hex_0a.Thm_GlobalTheory_IsPolynomialFunction_comp
import Theorems.hex_e0.hex_3d.Thm_GlobalTheory_IsRigFrame_comp
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_e1.hex_6e.Thm_GlobalTheory_KTrivSpread_TrivAlong_comp
import Theorems.hex_e2.hex_15.Thm_GlobalTheory_LevQuot_SemiTwist_comp
import Theorems.hex_25.hex_17.Thm_GlobalTheory_LevelTheta_Above_comp
import Theorems.hex_f2.hex_97.Thm_GlobalTheory_LocLift_IsExp_comp
import Theorems.hex_f3.hex_a9.Thm_GlobalTheory_MapToProj_Propor_comp
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_ed.hex_b0.Thm_GlobalTheory_PerfectPairing_Val_comp
import Theorems.hex_53.hex_87.Thm_GlobalTheory_PowUnif_IsHolFamily_comp
import Theorems.hex_f8.hex_13.Thm_GlobalTheory_ProjModelDim_IsHolFamily_eventually
import Theorems.hex_4f.hex_7f.Thm_GlobalTheory_PureType_IsHomFamily_comp
import Theorems.hex_93.hex_95.Thm_GlobalTheory_QBox_SV_prod
import Theorems.hex_06.hex_07.Thm_GlobalTheory_RelExp_HolAt_analyticAt
import Theorems.hex_55.hex_91.Thm_GlobalTheory_RelExp_HolAt_comp
import Theorems.hex_d4.hex_54.Thm_GlobalTheory_RelExp_HolAt_eventually
import Theorems.hex_c7.hex_8a.Thm_GlobalTheory_RelExp_isHolTo_of_holAt
import Theorems.hex_cf.hex_35.Thm_GlobalTheory_RepUniq_Frame_comp
import Theorems.hex_6d.hex_ab.Thm_GlobalTheory_RepUniq_Same_comp
import Theorems.hex_00.hex_fc.Thm_GlobalTheory_Retract_smooth
import Theorems.hex_1f.hex_25.Thm_GlobalTheory_RigidGeneric_Pulls_comp
import Theorems.hex_a8.hex_d7.Thm_GlobalTheory_SS_FrobLB_Fix_comp
import Theorems.hex_48.hex_2f.Thm_GlobalTheory_SS_FrobLB_Fix_id
import Theorems.hex_ae.hex_dc.Thm_GlobalTheory_SS_FrobSub_Raises_comp
import Theorems.hex_97.hex_b5.Thm_GlobalTheory_SS_Translates_Ext_comp
import Theorems.hex_87.hex_75.Thm_GlobalTheory_SecRingIso_Corresp_comp
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_c5.hex_cf.Thm_GlobalTheory_SpecialTorsion_Killed_comp
import Theorems.hex_18.hex_14.Thm_GlobalTheory_Specialise_Specializes_comp
import Theorems.hex_85.hex_b3.Thm_GlobalTheory_TUniq_Compat_comp
import Theorems.hex_6f.hex_f9.Thm_GlobalTheory_ThetaAffineGlue_IsMap_comp
import Theorems.hex_4c.hex_4a.Thm_GlobalTheory_ThetaAffineGlue_IsMap_id
import Theorems.hex_7b.hex_0a.Thm_GlobalTheory_ThetaCocycle_PullsBack_comp
import Theorems.hex_d2.hex_11.Thm_GlobalTheory_ThetaSpecialise_IsPull_comp
import Theorems.hex_96.hex_c1.Thm_GlobalTheory_TrivSubscheme_LocTrivOver_comp
import Theorems.hex_b3.hex_33.Thm_GlobalTheory_TrivSubscheme_TrivOver_comp
import Theorems.hex_ac.hex_b8.Thm_GlobalTheory_UT_PhiOrder_Rep_prod
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_0d.hex_0b.Thm_GlobalTheory_UU_RedOnto_Coords_comp
import Theorems.hex_21.hex_61.Thm_GlobalTheory_Unif_PolyStep_Rel_comp
import Theorems.hex_a0.hex_3b.Thm_GlobalTheory_UnivPol_smooth
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_bf.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_comp
import Theorems.hex_fd.hex_b8.Thm_GlobalTheory_ZH_TestMap_smooth
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_d6.hex_62.Thm_GlobalTheory_ZJ_KerSubgroup_Rel_comp
import Theorems.hex_4f.hex_ed.Thm_GlobalTheory_ZM_NearBuild_FibData_comp
import Theorems.hex_0c.hex_17.Thm_GlobalTheory_ZM_TMap_comp
import Theorems.hex_06.hex_95.Thm_GlobalTheory_ZM_UnivProp_TBy_comp
import Theorems.hex_00.hex_3e.Thm_GlobalTheory_ZV_ActsBy_comp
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
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_69.hex_3a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_comm
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_d4.hex_72.Thm_ReciprocityTheory_L2DbarEstimates_E_comm
import Theorems.hex_0b.hex_ba.Thm_ReciprocityTheory_L2DbarEstimates_Holo_smooth
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.RelExp
open AlgebraicGeometry CategoryTheory Limits NumberField ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.L2.Pj GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ShFam GlobalTheory.ShFam.BdArc Filter Topology
open ReciprocityTheory.ChartRestriction.G.FD (Data Frame Bor rmul lact mat col dmin Wt)
open scoped CategoryTheory.MonObj
namespace GlobalTheory.RelExp
theorem _root_.solution : ∀ (X : Scheme.{0}) (G : Over X) [GrpObj G] (y : ℂ → (Sp ℂ ⟶ X)) (r : ℝ), IsSemiAbelian G → 0 < r → IsHolTo (Metric.ball (0 : ℂ) r) y → ∃ (g : ℕ) (ρ : ℝ) (e : ∀ u, (Fin g → ℂ) → (Over.mk (y u) ⟶ G)), 0 < ρ ∧ ρ ≤ r ∧ IsHolTo (Metric.ball (0 : ℂ) ρ ×ˢ Set.univ) (fun q : ℂ × (Fin g → ℂ) => (show Sp ℂ ⟶ G.left from (e q.1 q.2).left)) ∧ (∀ u ∈ Metric.ball (0 : ℂ) ρ, (∀ z w, e u (z + w) = e u z * e u w) ∧ Function.Surjective (e u) ∧ IsHolTo Set.univ (fun z => (show Sp ℂ ⟶ G.left from (e u z).left)) ∧ (∀ w, ∃! v : epsPt (y u) ⟶ G, IsDerivAt0 (fun z => (e u z).left) w v.left) ∧ (∀ v : epsPt (y u) ⟶ G, spMap (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom ≫ v.left = (e u 0).left → ∃! w, IsDerivAt0 (fun z => (e u z).left) w v.left)) ∧ ∀ z₀, e 0 z₀ = 1 → ∃ ζ : ℂ → (Fin g → ℂ), ζ 0 = z₀ ∧ AnalyticAt ℂ ζ 0 ∧ ∀ᶠ u in 𝓝 (0 : ℂ), e u (ζ u) = 1 := by
  intro X G _ y r hG hr hy
  haveI := hG.comm
  let c : ℂ → (Fin 1 → ℂ) := fun u _ => u
  have hcA : ∀ u, AnalyticAt ℂ c u := fun u =>
    (ContinuousLinearMap.pi fun _ : Fin 1 => ContinuousLinearMap.id ℂ ℂ).analyticAt u
  let y' : (Fin 1 → ℂ) → (Sp ℂ ⟶ X) := fun b => y (b 0)
  let B : Set (Fin 1 → ℂ) := (fun b : Fin 1 → ℂ => b 0) ⁻¹' Metric.ball 0 r
  have hBo : IsOpen B := Metric.isOpen_ball.preimage (continuous_apply 0)
  have hb0 : (0 : Fin 1 → ℂ) ∈ B := by
    show (0 : ℂ) ∈ Metric.ball (0 : ℂ) r
    exact Metric.mem_ball_self hr
  have hy' : IsHolTo B y' := isHolTo_of_holAt hBo fun b hb =>
    HolAt.comp (a := y) (φ := fun b : Fin 1 → ℂ => b 0) ⟨_, Metric.isOpen_ball, hb, hy⟩
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 1 => ℂ) 0).analyticAt b)
  obtain ⟨g, B', e', hB'o, hb0', hprop, hfin⟩ :=
    exists_relative_exp_of_smooth X G 1 B y' 0 hG.smooth hG.geomConnected hBo hb0 hy'
  obtain ⟨ε, hε, hεB⟩ := Metric.isOpen_iff.mp hB'o 0 hb0'
  have hcB : ∀ u ∈ Metric.ball (0 : ℂ) (min ε r), c u ∈ B' := by
    intro u hu
    apply hεB
    rw [Metric.mem_ball, dist_zero_right]
    show ‖(fun _ : Fin 1 => u)‖ < ε
    rw [pi_norm_const]
    rw [Metric.mem_ball, dist_zero_right] at hu
    exact lt_of_lt_of_le hu (min_le_left _ _)
  refine ⟨g, min ε r, fun u => e' (c u), lt_min hε hr, min_le_right _ _, ?_, fun u hu => (hprop (c u) (hcB u hu)).2, ?_⟩
  · refine isHolTo_of_holAt (Metric.isOpen_ball.prod isOpen_univ) fun q hq => ?_
    exact ((hprop (c q.1) (hcB q.1 hq.1)).1 q.2).comp (φ := fun q : ℂ × (Fin g → ℂ) => (c q.1, q.2))
      (((ContinuousLinearMap.pi fun _ : Fin 1 => ContinuousLinearMap.fst ℂ ℂ (Fin g → ℂ)).prod
        (ContinuousLinearMap.snd ℂ ℂ (Fin g → ℂ))).analyticAt q)
  · intro z₀ hz₀
    obtain ⟨ζ, h1, h2, h3⟩ := hfin z₀ hz₀
    exact ⟨fun u => ζ (c u), h1, AnalyticAt.comp (f := c) (x := (0 : ℂ)) h2 (hcA 0), (hcA 0).continuousAt.tendsto.eventually h3⟩
end GlobalTheory.RelExp
