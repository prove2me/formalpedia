-- Prove2me | solution 1 for GlobalTheory.FinCover.exists_finite_surjective_cover
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T22:39:50.016493+00:00
-- url     : https://prove2.me/submissions/ef28d2f7-6cbe-468a-9670-49d9d66417a8

import Mathlib
import Definitions.hex_c8.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UOver
import Definitions.hex_55.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteSurjectiveCoverFromOpens
import Theorems.hex_99.hex_1f.Thm_GlobalTheory_FinCover_exists_finite_union
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_3d.hex_69.Thm_GlobalTheory_LocLift_HasLifts_lift
import Theorems.hex_4e.hex_a7.Thm_GlobalTheory_PushInv_range_snd
import Theorems.hex_8b.hex_f8.Thm_GlobalTheory_Specialise_specializes_iff
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_VB_IsVB_pullback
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


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.ZH GlobalTheory.UPoinc GlobalTheory.UCovSep
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.FinCover
namespace GlobalTheory.FinCover
theorem _root_.solution : ∀ (X Z : Scheme.{0}) (i : X ⟶ Z) (T : Type) [Finite T] (M : T → Scheme.{0}) (U : T → Z.Opens) (g : ∀ t, M t ⟶ (U t).toScheme), (∀ t, IsFinite (g t)) → (∀ t, Set.range i ⊆ (U t : Set Z)) → (∀ x : X, ∃ (t : T) (w : M t), (g t ≫ (U t).ι) w ⤳ i x) → ∃ (Y : Scheme.{0}) (q : Y ⟶ X), IsFinite q ∧ Surjective q ∧ ∀ (K : Type) [Field K] (y' : Sp K ⟶ Y), ∃ (t : T) (yM : Sp K ⟶ M t), yM ≫ g t ≫ (U t).ι = y' ≫ q ≫ i := by
  intro X Z i T _ M U g hg hU hx
  have hU' : ∀ t, Set.range i ⊆ Set.range (U t).ι := fun t => by
    rw [Scheme.Opens.range_ι]; exact hU t
  have := Fintype.ofFinite T
  let i' : ∀ t, X ⟶ (U t).toScheme := fun t => IsOpenImmersion.lift (U t).ι i (hU' t)
  have hi' : ∀ t, i' t ≫ (U t).ι = i := fun t => IsOpenImmersion.lift_fac _ _ _
  obtain ⟨Y, q, hq, hr, hK⟩ := exists_finite_union (fun t => pullback (g t) (i' t))
    (fun t => pullback.snd (g t) (i' t)) (fun t => by have := hg t; infer_instance) Finset.univ
  refine ⟨Y, q, hq, ⟨fun x => ?_⟩, fun K _ y' => ?_⟩
  · obtain ⟨t, w, hw⟩ := hx x
    have := hg t
    refine hr t (Finset.mem_univ t) ?_
    rw [Scheme.Pullback.range_snd]
    rw [← hi' t, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply,
      (U t).ι.isOpenEmbedding.isInducing.specializes_iff] at hw
    exact hw.mem_closed (g t).isClosedMap.isClosed_range ⟨w, rfl⟩
  · obtain ⟨t, z, hz⟩ := hK K y'
    refine ⟨t, z ≫ pullback.fst (g t) (i' t), ?_⟩
    rw [Category.assoc, pullback.condition_assoc, hi' t, ← Category.assoc, hz, Category.assoc]
end GlobalTheory.FinCover
