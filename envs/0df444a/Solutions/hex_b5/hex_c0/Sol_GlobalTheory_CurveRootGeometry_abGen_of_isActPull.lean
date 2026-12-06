-- Prove2me | solution 1 for GlobalTheory.CurveRootGeometry.abGen_of_isActPull
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T06:03:36.277084+00:00
-- url     : https://prove2.me/submissions/ff37474a-5237-43c7-9a06-1a532262c707

import Mathlib
import Definitions.hex_a4.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntEmbCoe
import Definitions.hex_49.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RosatiAdjOfIsGrpPullback
import Definitions.hex_db.hex_7c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabComp
import Definitions.hex_b3.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianGenericPullback
import Theorems.hex_30.hex_43.Thm_GlobalTheory_CurveRootGeometry_exists_genPt_comp_of_generic
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_d0.hex_a1.Thm_GlobalTheory_AbelianExp_HolOn_comp
import Theorems.hex_77.hex_1d.Thm_GlobalTheory_ComplexPointsGroup_IsContFamily_comp
import Theorems.hex_e1.hex_37.Thm_GlobalTheory_CurveRootGeometry_IsActPull_comp
import Theorems.hex_3a.hex_b0.Thm_GlobalTheory_Ex_RealAt_comp
import Theorems.hex_aa.hex_01.Thm_GlobalTheory_FunDescent_hom_ext
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_dc.hex_ad.Thm_GlobalTheory_ProjPoint_hom_ext
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_f9.hex_45.Thm_GlobalTheory_TorusPart_exists_isActPull_isRosati
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_66.hex_3a.Thm_GlobalTheory_VB_IsCohSub_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_da.hex_62.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_cancel
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
import Theorems.hex_92.hex_b5.Thm_Reformulated_AutPerF_Acris_hom_ext
import Theorems.hex_2e.hex_d8.Thm_Reformulated_AutPerF_BdR_hom_ext
import Theorems.hex_f9.hex_59.Thm_Reformulated_AutPerF_Bst_hom_ext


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
open CategoryTheory AlgebraicGeometry Limits
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.VB GlobalTheory.LieVB GlobalTheory.CurveRootGeometry
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.CurveRootGeometry
namespace GlobalTheory.CurveRootGeometry
theorem _root_.solution : ∀ (O : Type) [CommRing O] (c : O →+* O) (C C' : Scheme.{0}) [IsIntegral C] [IsIntegral C']
    (π : C' ⟶ C), π (genericPoint C') = genericPoint C → ∀ (G : Over C) [GrpObj G] (i : OAct O G) (G' : Over C')
    [GrpObj G'] (i' : OAct O G') (φ : G'.left ⟶ G.left), IsActPull i' i π φ → AbGen c i → AbGen c i' := by
  intro O _ c C C' _ _ π hπ G _ i G' _ i' φ hφ ⟨P, j, χ, hχ, hr⟩
  obtain ⟨f, hf⟩ := exists_genPt_comp_of_generic π hπ
  obtain ⟨P', j', ψ, hψ, hr'⟩ := GlobalTheory.TorusPart.exists_isActPull_isRosati O c _ _ f P j hr
  have hc := hψ.comp hχ
  rw [hf] at hc
  have w : (ψ ≫ χ) ≫ G.hom = (P'.A.hom ≫ genPt C') ≫ π := by
    rw [Category.assoc P'.A.hom]; exact hc.1.1.w
  have e₁ := hφ.1.1.lift_fst _ _ w
  have e₂ := hφ.1.1.lift_snd _ _ w
  refine ⟨P', j', hφ.1.1.lift _ _ w, ⟨IsGrpPullback.cancel hφ.1 (by rw [e₁]; exact hc.1) e₂, fun a => ?_⟩, hr'⟩
  apply hφ.1.1.hom_ext
  · rw [Category.assoc, e₁, hc.2, Category.assoc _ (i'.act a).left, hφ.2, ← Category.assoc _ φ, e₁]
  · rw [Category.assoc, e₂, Category.assoc _ (i'.act a).left, Over.w, e₂, ← Category.assoc, Over.w]
end GlobalTheory.CurveRootGeometry
