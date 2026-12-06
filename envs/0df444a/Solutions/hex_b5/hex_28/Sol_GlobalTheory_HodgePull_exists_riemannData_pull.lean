-- Prove2me | solution 1 for GlobalTheory.HodgePull.exists_riemannData_pull
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T05:13:48.135324+00:00
-- url     : https://prove2.me/submissions/0d4c8584-ae3f-4038-8e6a-af479a4bfca6

import Mathlib
import Definitions.hex_c1.hex_59.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsFlagModelHermSum
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Definitions.hex_d4.hex_79.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ClsLinCombSingle
import Definitions.hex_db.hex_7c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabComp
import Definitions.hex_91.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRiemannDataPull
import Theorems.hex_23.hex_1e.Thm_GlobalTheory_HodgePull_sqMap_comp
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_d0.hex_a1.Thm_GlobalTheory_AbelianExp_HolOn_comp
import Theorems.hex_69.hex_74.Thm_GlobalTheory_CechPic_pull_comp
import Theorems.hex_77.hex_1d.Thm_GlobalTheory_ComplexPointsGroup_IsContFamily_comp
import Theorems.hex_dc.hex_af.Thm_GlobalTheory_EffCartierData_pull_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_9d.hex_72.Thm_GlobalTheory_TorusCoord_IsPointOf_isPull
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_66.hex_3a.Thm_GlobalTheory_VB_IsCohSub_comp
import Theorems.hex_5e.hex_47.Thm_GlobalTheory_Weight_IsConj_pull
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.CxPts GlobalTheory.VB
noncomputable section
open GlobalTheory GlobalTheory.HodgePull
open GlobalTheory.Points GlobalTheory.HermFrame
namespace GlobalTheory.HodgePull
theorem _root_.solution {X Y : Scheme.{0}} {π : Y ⟶ X} {P : PPAS X} {P' : PPAS Y}
    {φ : P'.A.left ⟶ P.A.left} (hφ : IsGrpPullback P'.A P.A π φ) (hg : P'.g = P.g)
    (hc : P'.c = CechPic.pull (sqMap hφ.1.w) P.c) {z : Sp ℂ ⟶ Y} (d' : P'.RiemannData z) (t : ℂ) :
    ∃ d : P.RiemannData (z ≫ π), ∀ (W : P.A.left.Opens) (f f' : Γ(P.A.left, W)),
      form (dualGram (t • d.H)) (d.cov W f) (d.cov W f') =
        form (dualGram (t • d'.H)) (d'.cov (φ ⁻¹ᵁ W) (φ.app W f))
          (d'.cov (φ ⁻¹ᵁ W) (φ.app W f')) := by
  obtain ⟨A', isAb', g', sd', c', pol'⟩ := P'
  change g' = P.g at hg
  subst hg
  have hp := d'.isPull.comp hφ
  refine ⟨⟨d'.B, d'.φ ≫ φ, hp, d'.L, d'.isLB, ?_, d'.u, d'.H, d'.χ, d'.isAH⟩, fun W f f' => ?_⟩
  · rw [← sqMap_comp hφ.1.w d'.isPull.1.w hp.1.w, CechPic.pull_comp]
    change (CechPic.pull (sqMap d'.isPull.1.w)) (CechPic.pull (sqMap hφ.1.w) P.c) = _
    rw [← hc]
    exact d'.pol
  · have e (f : Γ(P.A.left, W)) (w : Fin P.g → ℂ) :
        valR ((d'.u.ex w).left ≫ d'.φ ≫ φ) W f =
          valR ((d'.u.ex w).left ≫ d'.φ) (φ ⁻¹ᵁ W) (φ.app W f) := by
      rw [← Category.assoc]
      exact valR_comp _ _ _ _
    exact congrArg₂ (form (dualGram (t • d'.H)))
      (funext fun a => congrArg (fun F => fderiv ℂ F 0 (Pi.single a 1)) (funext (e f)))
      (funext fun a => congrArg (fun F => fderiv ℂ F 0 (Pi.single a 1)) (funext (e f')))
end GlobalTheory.HodgePull
