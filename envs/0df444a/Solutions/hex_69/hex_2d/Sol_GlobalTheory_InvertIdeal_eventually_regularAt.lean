-- Prove2me | solution 1 for GlobalTheory.InvertIdeal.eventually_regularAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T20:34:48.419047+00:00
-- url     : https://prove2.me/submissions/d712d4e7-0ef0-44c1-8835-3d424dd2dc25

import Mathlib
import Definitions.hex_41.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsFlagFrame
import Definitions.hex_ee.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TopologicalKrullDimEqSucc
import Definitions.hex_2e.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_JGenSpecializes
import Definitions.hex_da.hex_68.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsModelRefinementGenerating
import Theorems.hex_87.hex_8e.Thm_GlobalTheory_InvertIdeal_exists_mul_pow
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_f0.hex_89.Thm_GlobalTheory_AddLaw_Represents_ne_zero
import Theorems.hex_16.hex_a5.Thm_GlobalTheory_Adelic_projSys_gen_mem
import Theorems.hex_0d.hex_20.Thm_GlobalTheory_AffineThickening_IsCoboundary_add
import Theorems.hex_3e.hex_47.Thm_GlobalTheory_AffineThickening_Lifts_add
import Theorems.hex_1e.hex_7c.Thm_GlobalTheory_AmpleBasis_Extends_add
import Theorems.hex_35.hex_9f.Thm_GlobalTheory_AmpleSpan_IsRatio_basicOpen
import Theorems.hex_c8.hex_79.Thm_GlobalTheory_Cartier_CartierDiv_IsEqn_nsmul
import Theorems.hex_2c.hex_75.Thm_GlobalTheory_Cartier_CartierDiv_eff_iff
import Theorems.hex_65.hex_5f.Thm_GlobalTheory_Cartier_IsRegularFn_ne_zero
import Theorems.hex_1b.hex_f6.Thm_GlobalTheory_Cartier_unitAt_fnOf_iff
import Theorems.hex_af.hex_b9.Thm_GlobalTheory_Cartier_unitAt_genericPoint
import Theorems.hex_1f.hex_30.Thm_GlobalTheory_ChowHt_IsChowFormCycle_ne_zero
import Theorems.hex_6c.hex_f1.Thm_GlobalTheory_ChowHt_IsChowFormCycle_nsmul
import Theorems.hex_42.hex_82.Thm_GlobalTheory_EndOnTorsion_IsLocus_add
import Theorems.hex_5a.hex_05.Thm_GlobalTheory_Ex_Arch_Dict_IsPt_add
import Theorems.hex_f2.hex_99.Thm_GlobalTheory_Ex_OneGen_UnivBasis_ne_zero
import Theorems.hex_17.hex_3f.Thm_GlobalTheory_FamFree_IsSecBasis_ne_zero
import Theorems.hex_c6.hex_6e.Thm_GlobalTheory_GeomPointSections_PullRel_add
import Theorems.hex_07.hex_ad.Thm_GlobalTheory_HasQExpansion_add
import Theorems.hex_cd.hex_46.Thm_GlobalTheory_IsInvariantSection_basicOpen_le
import Theorems.hex_67.hex_52.Thm_GlobalTheory_KS_IsCob_add
import Theorems.hex_37.hex_05.Thm_GlobalTheory_MatchTerm_Cl_add
import Theorems.hex_8b.hex_91.Thm_GlobalTheory_MultiHilbert_EventuallyPoly_add
import Theorems.hex_e3.hex_d7.Thm_GlobalTheory_ProjVar_Var_HasVal_add
import Theorems.hex_97.hex_31.Thm_GlobalTheory_ProjVar_Var_nef_add
import Theorems.hex_ee.hex_70.Thm_GlobalTheory_ProjVar_Var_nef_nsmul
import Theorems.hex_6d.hex_be.Thm_GlobalTheory_PsiScalIn_key
import Theorems.hex_39.hex_7d.Thm_GlobalTheory_SecRingIso_FnCorresp_add
import Theorems.hex_02.hex_1d.Thm_GlobalTheory_SecRingIso_IsQuot_add
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_61.hex_61.Thm_GlobalTheory_ThetaFn_HasAnConst_ne_zero
import Theorems.hex_12.hex_17.Thm_GlobalTheory_ThetaFn_IsFnT_add
import Theorems.hex_74.hex_82.Thm_GlobalTheory_TwistGen_exists_mul_pow
import Theorems.hex_c7.hex_95.Thm_GlobalTheory_UT_SmallPoint_exists_mul_pow
import Theorems.hex_84.hex_5b.Thm_GlobalTheory_UU_IsWt_add
import Theorems.hex_3a.hex_52.Thm_GlobalTheory_UnivBasisMove_Rel_add
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_da.hex_85.Thm_GlobalTheory_VolBasic_Eff_add
import Theorems.hex_22.hex_2b.Thm_GlobalTheory_VolBasic_Eff_nsmul
import Theorems.hex_88.hex_7d.Thm_GlobalTheory_VolPoly_IsSec_add
import Theorems.hex_f5.hex_ff.Thm_GlobalTheory_ZH_PowSec_Reg_add
import Theorems.hex_09.hex_37.Thm_GlobalTheory_ZH_SecValue_ValM_add
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_63.hex_60.Thm_GlobalTheory_ZH_TwSec_IsProd_add
import Theorems.hex_0d.hex_b0.Thm_GlobalTheory_ZJ_TestNorm_gen_mem
import Theorems.hex_49.hex_f6.Thm_GlobalTheory_exists_finset_iSup_eq_top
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
import Theorems.hex_c4.hex_c1.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_add
import Theorems.hex_bd.hex_fb.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_nsmul
import Theorems.hex_2d.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_add
import Theorems.hex_58.hex_fc.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_add
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_f4.hex_00.Thm_ReciprocityTheory_L2DbarEstimates_CkR_add
import Theorems.hex_b2.hex_8b.Thm_ReciprocityTheory_L2DbarEstimates_Ck_add
import Theorems.hex_ce.hex_c1.Thm_ReciprocityTheory_L2DbarEstimates_Holo_add
import Theorems.hex_39.hex_ee.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_add
import Theorems.hex_a1.hex_05.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_add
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
open AlgebraicGeometry CategoryTheory Limits NumberField IsDedekindDomain TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.TrueGeo GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.CechPic
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open ReciprocityTheory.ChartRestriction.G.DVR.FlatBC (algX)
open GlobalTheory.LineNorm GlobalTheory.TrueGeo.SmallSec
open GlobalTheory GlobalTheory.InvertIdeal
variable {X : Scheme.{0}} [IsIntegral X]
namespace GlobalTheory.InvertIdeal
theorem _root_.solution [CompactSpace X] {A : CartierDiv X} (hA : A.Eff) (E : CartierDiv X) {f : X.functionField}
    (hf : ∀ x, A.GeneratesAt x 1 → E.RegularAt x f) :
    ∀ᶠ N : ℕ in Filter.atTop, ∀ x, (E + N • A).RegularAt x f := by
  have key (x : X) : ∃ U : X.Opens, x ∈ U ∧ ∀ᶠ N : ℕ in Filter.atTop, ∀ y ∈ U, (E + N • A).RegularAt y f := by
    obtain ⟨U₁, h₁, a, ha⟩ := A.exists_isEqn_nhds x
    obtain ⟨U₂, h₂, g, hg⟩ := E.exists_isEqn_nhds x
    obtain ⟨U, hU, hx, hle⟩ := exists_isAffineOpen_mem_and_subset (memInf h₁ h₂)
    obtain ⟨α, hα⟩ := exists_fnOf_eq (gen_mem hx) fun y hy => CartierDiv.eff_iff.1 hA y a (ha y (hle hy).1)
    have hu {y : X} (hy : y ∈ U) : UnitAt y (a : X.functionField) ↔ y ∈ X.basicOpen α := by
      rw [← hα, unitAt_fnOf_iff hy]
    obtain ⟨n, γ, e⟩ := exists_mul_pow hU (gen_mem hx) α ((hu (gen_mem hx)).1 (unitAt_genericPoint a.ne_zero))
      (f := f * g) fun y hy => by
        have hy' := X.basicOpen_le α hy
        exact (hg y (hle hy').2).regularAt_iff.1 (hf y ⟨a, ha y (hle hy').1, by rw [one_mul]; exact (hu hy').2 hy⟩)
    refine ⟨U, hx, Filter.eventually_atTop.2 ⟨n, fun N hN y hy => ?_⟩⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hN
    refine ⟨_, (hg y (hle hy).2).add ((ha y (hle hy).1).nsmul _), ?_⟩
    have := regAt_fnOf hy (gen_mem hx) (γ * α ^ k)
    rw [map_mul, map_pow, e, hα] at this
    convert this using 1
    push_cast
    ring
  choose U hU h using key
  obtain ⟨T, hT⟩ := exists_finset_iSup_eq_top U hU
  filter_upwards [Filter.eventually_all.2 fun x : T => h x] with N hN y
  obtain ⟨x, hx⟩ := Opens.mem_iSup.1 (hT.ge (Set.mem_univ y))
  exact hN x y hx
end GlobalTheory.InvertIdeal
