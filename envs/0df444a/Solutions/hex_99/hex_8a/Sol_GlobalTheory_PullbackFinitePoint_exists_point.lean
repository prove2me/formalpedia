-- Prove2me | solution 1 for GlobalTheory.PullbackFinitePoint.exists_point
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T05:20:19.718978+00:00
-- url     : https://prove2.me/submissions/6d45357f-8720-48b0-af0f-fd6a558c26b0

import Mathlib
import Definitions.hex_c1.hex_59.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsFlagModelHermSum
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Definitions.hex_92.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ResidueDegreeOfIsOpenImmersion
import Definitions.hex_10.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullbackPointResidueNonzero
import Theorems.hex_93.hex_57.Thm_GlobalTheory_PullbackFinitePoint_residueDegree_ne_zero_iff_finite
import Theorems.hex_ed.hex_ba.Thm_GlobalTheory_PullbackFinitePoint_residueDegree_ne_zero_of_fieldPoint
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_d0.hex_a1.Thm_GlobalTheory_AbelianExp_HolOn_comp
import Theorems.hex_a3.hex_a1.Thm_GlobalTheory_AugCot_map_comp
import Theorems.hex_77.hex_1d.Thm_GlobalTheory_ComplexPointsGroup_IsContFamily_comp
import Theorems.hex_c4.hex_c3.Thm_GlobalTheory_Conormal_map_comp
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_4f.hex_62.Thm_GlobalTheory_FibreFlat_FlatOver_tensor
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_44.hex_65.Thm_GlobalTheory_IsAmpleLB_tensor
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_1c.hex_94.Thm_GlobalTheory_IsQuasiRegularSeq_tensor
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_b5.hex_44.Thm_GlobalTheory_MulPull_HasGen_inv
import Theorems.hex_5a.hex_d8.Thm_GlobalTheory_PairingLevels_Rep_congr
import Theorems.hex_88.hex_17.Thm_GlobalTheory_PairingLevels_Rep_inv
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_f8.hex_b0.Thm_GlobalTheory_SheafLES_map_comp
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_f5.hex_be.Thm_GlobalTheory_UU_IsWt_inv
import Theorems.hex_66.hex_3a.Thm_GlobalTheory_VB_IsCohSub_comp
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_VB_IsVB_pullback
import Theorems.hex_21.hex_62.Thm_GlobalTheory_VMetric_IsCInf_map
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_5c.hex_68.Thm_GlobalTheory_WeilMul_CommV_congr
import Theorems.hex_17.hex_1c.Thm_GlobalTheory_powGr_map_comp
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_96.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_congr
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp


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
open CategoryTheory AlgebraicGeometry TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.CxPts GlobalTheory.VB
open GlobalTheory GlobalTheory.PullbackFinitePoint
namespace GlobalTheory.PullbackFinitePoint
theorem _root_.solution : ∀ (X Y₁ Y₂ : Scheme.{0}) (f : Y₁ ⟶ X) (g : Y₂ ⟶ X) (y₁ : Y₁) (y₂ : Y₂),
    f y₁ = g y₂ → f.residueDegree y₁ ≠ 0 → g.residueDegree y₂ ≠ 0 →
    ∃ z : ↥(Limits.pullback f g), (Limits.pullback.fst f g) z = y₁ ∧
      (Limits.pullback.snd f g) z = y₂ ∧ (Limits.pullback.fst f g).residueDegree z ≠ 0 ∧
      (Limits.pullback.snd f g).residueDegree z ≠ 0 := by
  intro X Y₁ Y₂ f g y₁ y₂ h h₁ h₂
  let T : Scheme.Pullback.Triplet f g := Scheme.Pullback.Triplet.mk' y₁ y₂ h
  have hf : ((X.residueFieldCongr T.hx).inv ≫ f.residueFieldMap T.x).hom.Finite :=
    ((residueDegree_ne_zero_iff_finite f y₁).1 h₁).comp (RingHom.Finite.of_surjective _
      (ConcreteCategory.bijective_of_isIso (X.residueFieldCongr T.hx).inv).2)
  have hg : ((X.residueFieldCongr T.hy).inv ≫ g.residueFieldMap T.y).hom.Finite :=
    ((residueDegree_ne_zero_iff_finite g y₂).1 h₂).comp (RingHom.Finite.of_surjective _
      (ConcreteCategory.bijective_of_isIso (X.residueFieldCongr T.hy).inv).2)
  have hl : T.tensorInl.hom.Finite :=
    RingHom.finite_isStableUnderBaseChange.pushout_inl RingHom.finite_respectsIso _ _ hg
  have hr : T.tensorInr.hom.Finite := by
    have h₃ := RingHom.finite_isStableUnderBaseChange.pushout_inl RingHom.finite_respectsIso
      ((X.residueFieldCongr T.hy).inv ≫ g.residueFieldMap T.y) _ hf
    have h₄ := (RingHom.Finite.of_surjective _ (ConcreteCategory.bijective_of_isIso
      (Limits.pushoutSymmetry ((X.residueFieldCongr T.hy).inv ≫ g.residueFieldMap T.y)
        ((X.residueFieldCongr T.hx).inv ≫ f.residueFieldMap T.x)).hom).2).comp h₃
    have e := Limits.inl_comp_pushoutSymmetry_hom
      ((X.residueFieldCongr T.hy).inv ≫ g.residueFieldMap T.y)
      ((X.residueFieldCongr T.hx).inv ≫ f.residueFieldMap T.x)
    exact congr($(e).hom.Finite) ▸ h₄
  obtain ⟨m, hm⟩ := Ideal.exists_maximal T.tensor
  letI := Ideal.Quotient.field m
  let ρ : T.tensor ⟶ CommRingCat.of (T.tensor ⧸ m) := CommRingCat.ofHom (Ideal.Quotient.mk m)
  have hρ : ρ.hom.Finite := RingHom.Finite.of_surjective _ Ideal.Quotient.mk_surjective
  let q : Spec (CommRingCat.of (T.tensor ⧸ m)) := (⊥ : PrimeSpectrum (T.tensor ⧸ m))
  refine ⟨(Spec.map ρ ≫ T.SpecTensorTo) q, ?_, ?_, ?_, ?_⟩
  · rw [Scheme.Hom.comp_apply]
    exact T.fst_SpecTensorTo_apply _
  · rw [Scheme.Hom.comp_apply]
    exact T.snd_SpecTensorTo_apply _
  · refine residueDegree_ne_zero_of_fieldPoint _ _ T.x (T.tensorInl ≫ ρ) (hρ.comp hl) ?_ q
    rw [Category.assoc, T.specTensorTo_fst, Spec.map_comp, Category.assoc]
  · refine residueDegree_ne_zero_of_fieldPoint _ _ T.y (T.tensorInr ≫ ρ) (hρ.comp hr) ?_ q
    rw [Category.assoc, T.specTensorTo_snd, Spec.map_comp, Category.assoc]
end GlobalTheory.PullbackFinitePoint
