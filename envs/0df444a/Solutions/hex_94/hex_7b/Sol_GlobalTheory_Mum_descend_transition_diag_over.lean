-- Prove2me | solution 1 for GlobalTheory.Mum.descend_transition_diag_over
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T11:10:05.486289+00:00
-- url     : https://prove2.me/submissions/ec798868-6589-49bc-886b-298184540be5

import Mathlib
import Definitions.hex_ab.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChartSome
import Definitions.hex_dd.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDescentOfEqualisedProperCoverNormalStatement
import Definitions.hex_25.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DescentTransitionDiagonalInclusionOverBase
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_85.hex_43.Thm_GlobalTheory_KS_EpsBundle_uniq
import Theorems.hex_3d.hex_69.Thm_GlobalTheory_LocLift_HasLifts_lift
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_27.hex_81.Thm_GlobalTheory_MorDescent_uniq
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_VB_IsVB_pullback
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_b4.hex_8a.Thm_GlobalTheory_ZM_SegreCoord_uniq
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
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum
open GlobalTheory GlobalTheory.Mum
set_option maxHeartbeats 1000000
namespace GlobalTheory.Mum
theorem _root_.solution : ∀ (R : Type) [CommRing R] [IsDomain R] [IsNoetherianRing R] [IsIntegrallyClosed R] (S X : Scheme.{0}) (π : S ⟶ Sp R) (f : X ⟶ S), IsProper π → Surjective π → IsIntegral S → ∀ (U : Over (Sp R)), Flat U.hom → ∀ (J : Type) (e : J → (pullback U.hom π ⟶ X)), (∀ j, IsOpenImmersion (e j)) → (∀ j, e j ≫ f = pullback.snd _ _) → ∀ (V : J → J → U.left.Opens) (τ : ∀ i j, (V i j).toScheme ⟶ U.left), (∀ (i j : J) (a : ↥(pullback U.hom π)), pullback.fst U.hom π a ∈ V i j ↔ e i a ∈ Set.range (e j)) → (∀ (i j : J) (T : Scheme.{0}) (a b : T ⟶ pullback U.hom π) (v : T ⟶ (V i j).toScheme), a ≫ e i = b ≫ e j → v ≫ (V i j).ι = a ≫ pullback.fst _ _ → v ≫ τ i j = b ≫ pullback.fst _ _) → (∀ i, τ i i = (V i i).ι) ∧ (∀ i j, τ i j ≫ U.hom = (V i j).ι ≫ U.hom) := by
  intro R _ _ _ _ S X π f hprop hsurj hint U hU J e he hef V τ hV hτ

  have hsq : ∀ O : U.left.Opens, IsPullback (pullback.fst U.hom π ∣_ O)
      ((pullback.fst U.hom π ⁻¹ᵁ O).ι ≫ pullback.snd U.hom π) (O.ι ≫ U.hom) π := fun O =>
    (IsPullback.paste_horiz (isPullback_morphismRestrict (pullback.fst U.hom π) O).flip
      (IsPullback.of_hasPullback U.hom π).flip).flip
  have huniq : ∀ (O : U.left.Opens) (W : Scheme.{0}) (g₁ g₂ : O.toScheme ⟶ W),
      (pullback.fst U.hom π ∣_ O) ≫ g₁ = (pullback.fst U.hom π ∣_ O) ≫ g₂ → g₁ = g₂ :=
    fun O W g₁ g₂ h => GlobalTheory.MorDescent.uniq R S O.toScheme _ π (O.ι ≫ U.hom) _ _ hprop hsurj hint
      inferInstance (hsq O) W g₁ g₂ h
  refine ⟨fun i => ?_, fun i j => ?_⟩
  · apply huniq (V i i)
    have := hτ i i _ (pullback.fst U.hom π ⁻¹ᵁ V i i).ι (pullback.fst U.hom π ⁻¹ᵁ V i i).ι
      (pullback.fst U.hom π ∣_ V i i) rfl (morphismRestrict_ι _ _)
    rw [this, morphismRestrict_ι]
  · apply huniq (V i j)
    set Z := pullback.fst U.hom π ⁻¹ᵁ V i j
    have hr : Set.range (Z.ι ≫ e i) ⊆ Set.range (e j) := by
      rintro _ ⟨z, rfl⟩
      have hz : pullback.fst U.hom π (Z.ι z) ∈ V i j := by
        have h0 : Z.ι z = z.1 := Scheme.Opens.ι_apply _ _
        rw [h0]; exact z.2
      exact (hV i j (Z.ι z)).1 hz
    set b := IsOpenImmersion.lift (e j) (Z.ι ≫ e i) hr
    have hb : b ≫ e j = Z.ι ≫ e i := IsOpenImmersion.lift_fac _ _ _
    have h1 := hτ i j _ Z.ι b (pullback.fst U.hom π ∣_ V i j) hb.symm (morphismRestrict_ι _ _)
    have hbs : b ≫ pullback.snd U.hom π = Z.ι ≫ pullback.snd U.hom π := by
      calc b ≫ pullback.snd U.hom π = b ≫ e j ≫ f := by rw [hef]
        _ = Z.ι ≫ e i ≫ f := by rw [← Category.assoc, hb, Category.assoc]
        _ = Z.ι ≫ pullback.snd U.hom π := by rw [hef]
    rw [← Category.assoc, h1, Category.assoc, pullback.condition, ← Category.assoc, hbs,
      Category.assoc, ← pullback.condition, ← Category.assoc, ← morphismRestrict_ι, Category.assoc]
end GlobalTheory.Mum
