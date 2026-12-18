-- Prove2me | solution 1 for GlobalTheory.DenseGlue.exists_glue_of_rigid
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-17T23:44:35.021042+00:00
-- url     : https://prove2.me/submissions/a2067095-5e48-40c0-a86e-35f437075f08

import Mathlib
import Definitions.hex_65.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_USt
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_10.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_WhiskerLeftEqLift
import Definitions.hex_4a.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLineBundlePullOfIsLineBundleOnOpen
import Definitions.hex_71.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineBundleOnOpenPullCompIso
import Definitions.hex_9e.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCechLineBundleAmbientOfOpenImmersion
import Definitions.hex_82.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsLineBundleIsoOnOpenOfRestrictionIso
import Definitions.hex_6c.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineBundleIsoPullOfIsLineBundleIsoOnOpen
import Definitions.hex_5c.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPullbackGeneratorOfTrivialOnOpen
import Definitions.hex_ac.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLineBundleIsoNormalisedAlongSectionRetract
import Definitions.hex_ba.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineBundleGlueOfOpenCoverCocycle
import Definitions.hex_d2.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitDvrOfCover
import Definitions.hex_26.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsExtensionOfLocal
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_e1.hex_83.Thm_GlobalTheory_ChartFrames_exists_norm
import Theorems.hex_5f.hex_43.Thm_GlobalTheory_CurveEndo_exists_norm
import Theorems.hex_30.hex_d1.Thm_GlobalTheory_DeRham_IsPolForm_pull
import Theorems.hex_10.hex_aa.Thm_GlobalTheory_DenseGlue_exists_cocycle
import Theorems.hex_55.hex_58.Thm_GlobalTheory_EvenTriv_exists_norm
import Theorems.hex_74.hex_a4.Thm_GlobalTheory_FormalPoint_IsPointOf_pull
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_22.hex_14.Thm_GlobalTheory_KS_InvHom_pull
import Theorems.hex_1b.hex_bf.Thm_GlobalTheory_LBDescent_exists_cocycle
import Theorems.hex_59.hex_44.Thm_GlobalTheory_LabelsAgree_exists_norm
import Theorems.hex_c7.hex_b9.Thm_GlobalTheory_ModFam_IsLev_pull
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_6e.hex_fd.Thm_GlobalTheory_PicGlue_exists_norm
import Theorems.hex_4a.hex_49.Thm_GlobalTheory_PicGlue_isoOn_of_lbIso
import Theorems.hex_5e.hex_74.Thm_GlobalTheory_PicGlue_lb_glue
import Theorems.hex_e5.hex_c4.Thm_GlobalTheory_PicGlue_retract_section_apply
import Theorems.hex_51.hex_f3.Thm_GlobalTheory_PicGlue_rigOn_of_triv_open
import Theorems.hex_e1.hex_ef.Thm_GlobalTheory_PullGenG_exists_norm
import Theorems.hex_76.hex_ef.Thm_GlobalTheory_QuotientNorm_exists_norm
import Theorems.hex_bd.hex_1d.Thm_GlobalTheory_SS_FrobSub_Raises_pull
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_68.hex_08.Thm_GlobalTheory_ThetaSplit_exists_cocycle
import Theorems.hex_2d.hex_a2.Thm_GlobalTheory_TorsFrame_exists_norm
import Theorems.hex_90.hex_26.Thm_GlobalTheory_TorsionLift_Im_pull
import Theorems.hex_e0.hex_ee.Thm_GlobalTheory_TorsionLift_Tp_pull
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_ec.hex_60.Thm_GlobalTheory_UT_CoefVal_HV_le
import Theorems.hex_a2.hex_06.Thm_GlobalTheory_UU_IsWt_pull
import Theorems.hex_5e.hex_47.Thm_GlobalTheory_Weight_IsConj_pull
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
import Theorems.hex_e7.hex_d0.Thm_P2M_UpperTheory_Reformulated_B_Qe3b_measurePreserving_swapPi__572dad87e320
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_74.hex_a5.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux11__5b656cfe231c
import Theorems.hex_41.hex_2a.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux12__47cd1097fb73
import Theorems.hex_77.hex_58.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux1__46bcffb5dcdc
import Theorems.hex_d7.hex_9d.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux2__390a7bbeff16
import Theorems.hex_ef.hex_74.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux3__73b85d5b6fef
import Theorems.hex_5a.hex_a6.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_laurent_T_neg_one_mul_T_one__cb89f582ff5e
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy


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
open GlobalTheory GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.UChart
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.DenseGlue
open GlobalTheory.PicGlue GlobalTheory.CechPic
namespace GlobalTheory.DenseGlue
theorem _root_.solution {X P : Scheme.{0}} [IsLocallyNoetherian X] [GlobalTheory.IsNormalScheme X] [IsReduced X]
    (U : X.Opens) [IsDominant U.ι] (p : P ⟶ X) [Smooth p] [GeometricallyIntegral p] {e : X ⟶ P}
    (he : e ≫ p = 𝟙 X) {L₀ : LB P} (h₀ : IsOn (p ⁻¹ᵁ U) L₀) (t₀ : ∃ t : LB.Gen (L₀.pull (U.ι ≫ e)), t.IsGen)
    {Ix : Type} (V : Ix → X.Opens) (hV : ∀ y, ∃ i, y ∈ V i) (L : Ix → LB P) (hL : ∀ i, IsOn (p ⁻¹ᵁ V i) (L i))
    (t : ∀ i, ∃ t : LB.Gen ((L i).pull ((V i).ι ≫ e)), t.IsGen)
    (hi : ∀ i, LBIso ((L i).pull (p ⁻¹ᵁ (V i ⊓ U)).ι) (L₀.pull (p ⁻¹ᵁ (V i ⊓ U)).ι)) :
    ∃ N : LB P, N.IsLB ∧ ∀ i, ∃ v : Cmp (p ⁻¹ᵁ V i) N (L i), IsoOn (p ⁻¹ᵁ V i) N (L i) v := by
  have hpe := retract_section_apply p e he
  have hR : ∀ {W : X.Opens} {M : LB P}, IsOn (p ⁻¹ᵁ W) M → (∃ t : LB.Gen (M.pull (W.ι ≫ e)), t.IsGen) →
      ∃ r : RigD e M, RigOn e M r := fun {W M} hM ht ↦
    rigOn_of_triv_open P X e W M (fun a y hy ↦ by
      have : p (e y) ∈ W := hM.le a hy
      rwa [hpe] at this) ht
  obtain ⟨r₀, hr₀⟩ := hR h₀ t₀
  choose r hr using fun i ↦ hR (hL i) (t i)
  have hv : ∀ i, ∃ v : Cmp (p ⁻¹ᵁ (V i ⊓ U)) (L i) L₀, IsoOn _ (L i) L₀ v ∧
      PicGlue.Norm e _ (L i) L₀ v (r i) r₀ := fun i ↦ by
    obtain ⟨w, hw⟩ := isoOn_of_lbIso P _ (L i) L₀ (hi i)
    exact exists_norm P X p e he _ _ _ (L i) L₀ w (r i) r₀ (hL i) h₀ (fun _ h ↦ h.1) (fun _ h ↦ h.2) hw (hr i) hr₀
  choose v hv hn using hv
  obtain ⟨w, hw, hc⟩ := exists_cocycle U p he h₀ r₀ V L hL r v hv hn
  exact lb_glue P Ix (fun i ↦ p ⁻¹ᵁ V i) L w (fun x ↦ hV (p x)) hL hw hc
end GlobalTheory.DenseGlue
