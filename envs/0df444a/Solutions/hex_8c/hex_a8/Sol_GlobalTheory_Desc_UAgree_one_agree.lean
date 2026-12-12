-- Prove2me | solution 1 for GlobalTheory.Desc.UAgree.one_agree
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-12T12:24:59.06233+00:00
-- url     : https://prove2.me/submissions/6eba2655-1470-4fab-bc01-2f5f2edbac31

import Definitions.hex_94.hex_66.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SubsetSpanBy
import Definitions.hex_76.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GrpLawAndUnitAgreeOfOpenInDescentModel
import Theorems.hex_87.hex_46.Thm_GlobalTheory_Desc_UAgree_ext_generic
import Theorems.hex_c4.hex_b5.Thm_GlobalTheory_Desc_UAgree_gen_one
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_38.hex_b8.Thm_GlobalTheory_LocDerExt_sep
import Theorems.hex_3d.hex_69.Thm_GlobalTheory_LocLift_HasLifts_lift
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_6d.hex_be.Thm_GlobalTheory_PsiScalIn_key
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_a5.hex_ef.Thm_GlobalTheory_SS_SectionTranslation_ext_generic
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_67.hex_b1.Thm_GlobalTheory_SecSpread_ext_generic
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_fb.hex_e2.Thm_GlobalTheory_UT_CoefVal_sep
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_VB_IsVB_pullback
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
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
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.Cartier GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef
open scoped CategoryTheory.Obj
open GlobalTheory.Desc
noncomputable section
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Desc GlobalTheory.Desc.UAgree
variable {σ : Setup} (E : Emb σ)
namespace GlobalTheory.Desc.UAgree
theorem _root_.solution {S₁ S₂ : Scheme.{0}} (s₁ : S₁ ⟶ Sp σ.R) (s₂ : S₂ ⟶ Sp σ.R)
    (H₁ : Over S₁) [GrpObj H₁] (H₂ : Over S₂) [GrpObj H₂] (h₁ : H₁.left ⟶ E.P) (h₂ : H₂.left ⟶ E.P)
    [Flat s₁] [Flat s₂] (w₁ : h₁ ≫ E.p = H₁.hom ≫ s₁) (w₂ : h₂ ≫ E.p = H₂.hom ≫ s₂)
    (m₁ : MulAgree H₁ σ.A h₁ E.ιA) (m₂ : MulAgree H₂ σ.A h₂ E.ιA) : OneAgree s₁ s₂ H₁ H₂ h₁ h₂ := by
  haveI := E.sep
  obtain ⟨Z, u₁, u₂, hP, _⟩ : ∃ (Z : Scheme.{0}) (u₁ : Z ⟶ S₁) (u₂ : Z ⟶ S₂), IsPullback u₁ u₂ s₁ s₂ ∧ Flat u₁ :=
    ⟨_, _, _, IsPullback.of_hasPullback _ _, inferInstance⟩
  have key : (1 : Over.mk u₁ ⟶ H₁).left ≫ h₁ = (1 : Over.mk u₂ ⟶ H₂).left ≫ h₂ := by
    haveI : Flat (u₁ ≫ s₁) := inferInstance
    refine ext_generic σ.hf (u₁ ≫ s₁) E.p _ _ ?_ ?_ ?_
    · rw [Category.assoc, w₁, ← Category.assoc, Over.w]; rfl
    · rw [Category.assoc, w₂, ← Category.assoc, Over.w]; exact hP.w.symm
    · have hk : (pullback.fst (u₁ ≫ s₁) (awayMap σ.f) ≫ u₁) ≫ s₁ =
          pullback.snd (u₁ ≫ s₁) (awayMap σ.f) ≫ awayMap σ.f := by
        rw [Category.assoc]; exact pullback.condition
      have hk' : (pullback.fst (u₁ ≫ s₁) (awayMap σ.f) ≫ u₂) ≫ s₂ =
          pullback.snd (u₁ ≫ s₁) (awayMap σ.f) ≫ awayMap σ.f := by
        rw [Category.assoc, ← hP.w]; exact pullback.condition
      let J₁ : Over.mk (pullback.fst (u₁ ≫ s₁) (awayMap σ.f) ≫ u₁) ⟶ Over.mk u₁ :=
        Over.homMk (pullback.fst _ _) rfl
      let J₂ : Over.mk (pullback.fst (u₁ ≫ s₁) (awayMap σ.f) ≫ u₂) ⟶ Over.mk u₂ :=
        Over.homMk (pullback.fst _ _) rfl
      calc pullback.fst (u₁ ≫ s₁) (awayMap σ.f) ≫ (1 : Over.mk u₁ ⟶ H₁).left ≫ h₁
            = (J₁ ≫ (1 : Over.mk u₁ ⟶ H₁)).left ≫ h₁ := by rw [Over.comp_left, Category.assoc]; rfl
        _ = (1 : Over.mk (pullback.fst (u₁ ≫ s₁) (awayMap σ.f) ≫ u₁) ⟶ H₁).left ≫ h₁ := by
            rw [MonObj.comp_one]
        _ = (1 : Over.mk (pullback.snd (u₁ ≫ s₁) (awayMap σ.f)) ⟶ σ.A).left ≫ E.ιA :=
            gen_one E H₁ h₁ w₁ m₁ _ _ hk
        _ = (1 : Over.mk (pullback.fst (u₁ ≫ s₁) (awayMap σ.f) ≫ u₂) ⟶ H₂).left ≫ h₂ :=
            (gen_one E H₂ h₂ w₂ m₂ _ _ hk').symm
        _ = (J₂ ≫ (1 : Over.mk u₂ ⟶ H₂)).left ≫ h₂ := by rw [MonObj.comp_one]
        _ = pullback.fst (u₁ ≫ s₁) (awayMap σ.f) ≫ (1 : Over.mk u₂ ⟶ H₂).left ≫ h₂ := by
            rw [Over.comp_left, Category.assoc]; rfl
  intro T t₁ t₂ hw
  obtain ⟨g, hg1, hg2⟩ : ∃ g, g ≫ u₁ = t₁ ∧ g ≫ u₂ = t₂ :=
    ⟨hP.lift t₁ t₂ hw, hP.lift_fst _ _ _, hP.lift_snd _ _ _⟩
  let G : Over.mk t₁ ⟶ Over.mk u₁ := Over.homMk g hg1
  let G' : Over.mk t₂ ⟶ Over.mk u₂ := Over.homMk g hg2
  calc (1 : Over.mk t₁ ⟶ H₁).left ≫ h₁ = (G ≫ (1 : Over.mk u₁ ⟶ H₁)).left ≫ h₁ := by rw [MonObj.comp_one]
    _ = g ≫ (1 : Over.mk u₁ ⟶ H₁).left ≫ h₁ := by rw [Over.comp_left, Category.assoc]; rfl
    _ = g ≫ (1 : Over.mk u₂ ⟶ H₂).left ≫ h₂ := by rw [key]
    _ = (G' ≫ (1 : Over.mk u₂ ⟶ H₂)).left ≫ h₂ := by rw [Over.comp_left, Category.assoc]; rfl
    _ = (1 : Over.mk t₂ ⟶ H₂).left ≫ h₂ := by rw [MonObj.comp_one]
end GlobalTheory.Desc.UAgree
