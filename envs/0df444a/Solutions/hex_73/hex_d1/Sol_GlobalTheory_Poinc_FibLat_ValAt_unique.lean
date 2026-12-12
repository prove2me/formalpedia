-- Prove2me | solution 1 for GlobalTheory.Poinc.FibLat.ValAt.unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-12T10:02:41.152264+00:00
-- url     : https://prove2.me/submissions/3eb72dd7-70c0-446b-ba7d-4df768bdbeb6

import Mathlib
import Definitions.hex_cc.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TorMatch
import Definitions.hex_b6.hex_4b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LabRange
import Definitions.hex_9c.hex_d5.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_ImmersedBy
import Definitions.hex_1f.hex_26.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UniformisationTorusMonoAndFactor
import Definitions.hex_90.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCommonFieldOfFieldPointsSamePoint
import Definitions.hex_b2.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTorPartTorusExtension
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_34.hex_56.Thm_GlobalTheory_AdicColimit_IsAdicColimit_hom_ext
import Theorems.hex_5a.hex_ee.Thm_GlobalTheory_CoverGlue_hom_ext
import Theorems.hex_aa.hex_01.Thm_GlobalTheory_FunDescent_hom_ext
import Theorems.hex_38.hex_0f.Thm_GlobalTheory_GenScheme_hom_ext
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_56.hex_53.Thm_GlobalTheory_KernelYoneda_hom_ext
import Theorems.hex_3d.hex_69.Thm_GlobalTheory_LocLift_HasLifts_lift
import Theorems.hex_6d.hex_a3.Thm_GlobalTheory_MatchCoord_MeetsOpens_hom_ext
import Theorems.hex_3b.hex_89.Thm_GlobalTheory_PointwiseRegular_hom_ext
import Theorems.hex_dc.hex_ad.Thm_GlobalTheory_ProjPoint_hom_ext
import Theorems.hex_6d.hex_be.Thm_GlobalTheory_PsiScalIn_key
import Theorems.hex_07.hex_d9.Thm_GlobalTheory_QuotientDescent_hom_ext
import Theorems.hex_ef.hex_96.Thm_GlobalTheory_SS_ArcInf_IsChart_hom_ext
import Theorems.hex_fd.hex_0a.Thm_GlobalTheory_Specialise_LocAt_hom_ext
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_39.hex_d0.Thm_GlobalTheory_ZM_SFam_hom_ext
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
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.ZH
open scoped CategoryTheory.Obj
open GlobalTheory.Poinc GlobalTheory.TorusPart
open Classical
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Poinc GlobalTheory.Poinc.FibLat
open GlobalTheory.SplitTorus (torusMap bcMap)
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] {M : RatModel o Ω} {G : Over M.Z}
namespace GlobalTheory.Poinc.FibLat
namespace ValAt
theorem _root_.solution [IsSeparated G.hom] {gγ : Over.mk M.pt ⟶ G} {T : Scheme.{0}} {s : T ⟶ M.Z} {v v' : T ⟶ G.left}
    (h : ValAt gγ s v) (h' : ValAt gγ s v') : v = v' := by
  obtain ⟨W, h, t, ⟨h1, h2⟩, ht, rfl⟩ := h
  obtain ⟨W', h', t', ⟨h1', h2'⟩, ht', rfl⟩ := h'
  by_cases hT : IsEmpty T
  · exact (isInitialOfIsEmpty (X := T)).hom_ext _ _
  obtain ⟨x₀⟩ := not_isEmpty_iff.1 hT
  have hne : ((W ⊓ W' : M.Z.Opens) : Set M.Z).Nonempty :=
    ⟨s x₀, by rw [← ht]; exact (t x₀).2, by rw [← ht']; exact (t' x₀).2⟩
  have : Nonempty (W ⊓ W' : M.Z.Opens).toScheme := ⟨⟨_, hne.some_mem⟩⟩
  have : IsIntegral (W ⊓ W' : M.Z.Opens).toScheme := isIntegral_of_isOpenImmersion (W ⊓ W').ι
  have hr : Set.range M.pt ⊆ Set.range (W ⊓ W').ι := by
    rintro _ ⟨w, rfl⟩
    rw [Scheme.Opens.range_ι]
    exact M.top_le_preimage_pt hne (x := w) trivial
  let x := IsOpenImmersion.lift (W ⊓ W').ι M.pt hr
  have hx : x ≫ (W ⊓ W').ι = M.pt := IsOpenImmersion.lift_fac _ _ _
  have : IsDominant (x ≫ (W ⊓ W').ι) := hx ▸ M.isDominant_pt
  have : IsDominant x := IsDominant.of_comp_of_isOpenImmersion x (W ⊓ W').ι
  have key : M.Z.homOfLE (inf_le_left : W ⊓ W' ≤ W) ≫ h = M.Z.homOfLE (inf_le_right : W ⊓ W' ≤ W') ≫ h' := by
    refine ext_of_isDominant_of_isSeparated (s := G.hom) ?_ x ?_
    · rw [Category.assoc, Category.assoc, h1, h1', Scheme.homOfLE_ι, Scheme.homOfLE_ι]
    · rw [← Category.assoc, ← Category.assoc, h2 _ (by rw [Category.assoc, Scheme.homOfLE_ι, hx]),
        h2' _ (by rw [Category.assoc, Scheme.homOfLE_ι, hx])]
  have hs : Set.range s ⊆ Set.range (W ⊓ W').ι := by
    rintro _ ⟨w, rfl⟩
    rw [Scheme.Opens.range_ι]
    exact ⟨by rw [← ht]; exact (t w).2, by rw [← ht']; exact (t' w).2⟩
  let u := IsOpenImmersion.lift (W ⊓ W').ι s hs
  have hu : u ≫ (W ⊓ W').ι = s := IsOpenImmersion.lift_fac _ _ _
  have e : t = u ≫ M.Z.homOfLE inf_le_left := by
    rw [← cancel_mono W.ι, Category.assoc, Scheme.homOfLE_ι, hu, ht]
  have e' : t' = u ≫ M.Z.homOfLE inf_le_right := by
    rw [← cancel_mono W'.ι, Category.assoc, Scheme.homOfLE_ι, hu, ht']
  rw [e, e', Category.assoc, Category.assoc, key]
end ValAt
end GlobalTheory.Poinc.FibLat
