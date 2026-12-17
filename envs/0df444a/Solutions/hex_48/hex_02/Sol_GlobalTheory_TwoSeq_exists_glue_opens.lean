-- Prove2me | solution 1 for GlobalTheory.TwoSeq.exists_glue_opens
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T17:35:58.607785+00:00
-- url     : https://prove2.me/submissions/cc0194c2-d694-439e-ac3b-715121395ec5

import Mathlib
import Definitions.hex_36.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ShortExactOfCover
import Definitions.hex_d3.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ShortExactMapOfIso
import Theorems.hex_92.hex_17.Thm_GlobalTheory_TwoSeq_exists_glue
import Theorems.hex_2b.hex_ab.Thm_GlobalTheory_TwoSeq_range_inf_le
import Theorems.hex_ee.hex_9a.Thm_GlobalTheory_ArtinKernel_exists_glue
import Theorems.hex_4a.hex_d8.Thm_GlobalTheory_CocycleGlue_exists_glue
import Theorems.hex_8c.hex_14.Thm_GlobalTheory_CubeFrame_exists_glue
import Theorems.hex_94.hex_41.Thm_GlobalTheory_FamRep_exists_glue
import Theorems.hex_5e.hex_7c.Thm_GlobalTheory_GlueModels_exists_glue
import Theorems.hex_24.hex_aa.Thm_GlobalTheory_GroupGlue_exists_glue
import Theorems.hex_85.hex_cb.Thm_GlobalTheory_HolSecAlg_exists_glue
import Theorems.hex_6d.hex_2b.Thm_GlobalTheory_KS_Square_exists_glue
import Theorems.hex_e5.hex_71.Thm_GlobalTheory_PartialBundleGlue_exists_glue
import Theorems.hex_4e.hex_b3.Thm_GlobalTheory_PowerPullback_backward
import Theorems.hex_17.hex_4b.Thm_GlobalTheory_PullHermitian_exists_glue
import Theorems.hex_b6.hex_51.Thm_GlobalTheory_RigidBundleGlue_exists_glue
import Theorems.hex_4f.hex_bd.Thm_GlobalTheory_SS_exists_glue
import Theorems.hex_61.hex_b0.Thm_GlobalTheory_SecSpread_exists_glue
import Theorems.hex_cf.hex_49.Thm_GlobalTheory_SelfCube_exists_glue
import Theorems.hex_6a.hex_30.Thm_GlobalTheory_ThetaAffineGlue_exists_glue
import Theorems.hex_45.hex_2f.Thm_GlobalTheory_ThickGlue_exists_glue
import Theorems.hex_a4.hex_30.Thm_GlobalTheory_TorusQuotientGlue_exists_glue
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_VB_IsVB_pullback
import Theorems.hex_19.hex_9b.Thm_GlobalTheory_ZH_FrameNorm_exists_glue
import Theorems.hex_68.hex_e7.Thm_GlobalTheory_ZH_GlueTheta_exists_glue
import Theorems.hex_9b.hex_ac.Thm_GlobalTheory_ZH_PowSec_exists_glue
import Theorems.hex_27.hex_23.Thm_GlobalTheory_ZM_UnivProp_exists_glue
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
import Theorems.hex_74.hex_a5.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux11__5b656cfe231c
import Theorems.hex_41.hex_2a.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux12__47cd1097fb73
import Theorems.hex_77.hex_58.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux1__46bcffb5dcdc
import Theorems.hex_d7.hex_9d.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux2__390a7bbeff16
import Theorems.hex_ef.hex_74.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux3__73b85d5b6fef
import Theorems.hex_5a.hex_a6.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_laurent_T_neg_one_mul_T_one__cb89f582ff5e
import Theorems.hex_d0.hex_09.Thm_ReciprocityTheory_ChartRestriction_G_DVR_FlatBC_exists_glue
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory AlgebraicGeometry Limits TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.VB GlobalTheory.LieVB GlobalTheory.IndefiniteRowSideFullHecke.FrobeniusTwistEigen GlobalTheory.CurveRootGeometry
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.TwoSeq
local notation "pb" => Scheme.Modules.pullback
variable {O : Type} [CommRing O] {X : Scheme.{0}} {A B A' B' : X.Modules}
  {α : O →+* End A} {β : O →+* End B} {α' : O →+* End A'} {β' : O →+* End B'} {r : ℕ}
namespace GlobalTheory.TwoSeq
theorem _root_.solution {ι : Type} (U : X.Opens) (V : ι → X.Opens) (hd : ∀ i j, i ≠ j → V i ⊓ V j ≤ U)
    (hc : U ⊔ ⨆ i, V i = ⊤) (d₀ : DatumOn α β α' β' r U.ι) (d' : ∀ i, DatumOn α β α' β' r (V i).ι)
    (φ : ∀ i, (pb (X.homOfLE (inf_le_left : V i ⊓ U ≤ V i))).obj (d' i).D ≅
      (pb (X.homOfLE (inf_le_right : V i ⊓ U ≤ U))).obj d₀.D)
    (hφ : ∀ i, Agree (d' i) d₀ (inf_square (V i) U) (φ i)) :
    ∃ (d : Datum α β α' β' r) (e : (pb U.ι).obj d.D ≅ d₀.D) (e' : ∀ i, (pb (V i).ι).obj d.D ≅ (d' i).D),
      RestrictsTo d d₀ e ∧ (∀ i, RestrictsTo d (d' i) (e' i)) ∧
      ∀ i, InducesIso (inf_square (V i) U) (e' i) e (φ i) := by
  have h₁ : ∀ i, U.ι.opensRange ⊓ (V i).ι.opensRange ≤
      (X.homOfLE (inf_le_right : V i ⊓ U ≤ U) ≫ U.ι).opensRange := fun i => range_inf_le (V i) U
  have h₂ : ∀ i j, i ≠ j → (V i).ι.opensRange ⊓ (V j).ι.opensRange ≤ U.ι.opensRange := fun i j h => by
    rw [Scheme.Opens.opensRange_ι, Scheme.Opens.opensRange_ι, Scheme.Opens.opensRange_ι]
    exact hd i j h
  have h₃ : ∀ x : X, x ∈ U.ι.opensRange ∨ ∃ i, x ∈ (V i).ι.opensRange := fun x => by
    have : x ∈ U ⊔ ⨆ i, V i := by rw [hc]; trivial
    rcases Opens.mem_sup.1 this with h | h
    · exact .inl (by rwa [Scheme.Opens.opensRange_ι])
    · obtain ⟨i, hi⟩ := Opens.mem_iSup.1 h
      exact .inr ⟨i, by rwa [Scheme.Opens.opensRange_ι]⟩
  exact exists_glue (T := U) (T' := fun i => V i) (S := fun i => (V i ⊓ U : X.Opens)) (a := U.ι)
    (a' := fun i => (V i).ι) (b := fun i => X.homOfLE (inf_le_left : V i ⊓ U ≤ V i))
    (c := fun i => X.homOfLE (inf_le_right : V i ⊓ U ≤ U)) (fun i => inf_square (V i) U) h₁ h₂ h₃ d₀ d' φ hφ
end GlobalTheory.TwoSeq
