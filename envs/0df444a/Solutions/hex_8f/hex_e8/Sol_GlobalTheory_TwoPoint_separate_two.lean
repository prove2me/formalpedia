-- Prove2me | solution 1 for GlobalTheory.TwoPoint.separate_two
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T10:50:36.486604+00:00
-- url     : https://prove2.me/submissions/284288ae-02d7-4057-8f0c-003be1ab47d0

import Mathlib
import Definitions.hex_b8.hex_ba.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsLogCanonicalMultipleCanonical_ba147a4b1805030e
import Definitions.hex_8e.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CuspIso
import Definitions.hex_e2.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_Divisors_WellChosen
import Definitions.hex_27.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BaseChangeSmoothProjectiveVarietyProperties
import Definitions.hex_b9.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AmpleModuloEffectiveAwayFromPointPullAffine
import Definitions.hex_78.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsNefLineBundleBaseChangeFieldExtension
import Definitions.hex_67.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsBigLineBundleOfSmulClassEqAmpleAtAddNef
import Definitions.hex_f3.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneLeIntersectionNumberSubvarietyThroughPositive
import Definitions.hex_a3.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNefBigOfClassEqSmulAddSmul
import Definitions.hex_67.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PowMulIntersectionLeOfNefClassOnClosed
import Definitions.hex_fd.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NadelVanishingCanonicalAddBoundary
import Definitions.hex_ab.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BaseChangeSectionsFiniteSpan
import Definitions.hex_36.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SectionOverFieldEqOfClosedPointImageEq
import Definitions.hex_ef.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsClosedImageSectionProjectiveOverField
import Definitions.hex_61.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineBundleValueAtPointNeZeroIffMemNonzeroLocus
import Definitions.hex_fe.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEmbeddingsAgreeOnSubfieldNe
import Definitions.hex_e6.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAffineOpenPreimageOfIsPullback
import Definitions.hex_1a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeparatesOnSmoothOfPair
import Theorems.hex_1b.hex_9e.Thm_GlobalTheory_TwoPoint_nef_pull
import Theorems.hex_c0.hex_86.Thm_GlobalTheory_TwoPoint_sum_val_pull_eq_zero
import Theorems.hex_b6.hex_b9.Thm_GlobalTheory_TwoPoint_exists_val_eq_tens_pull
import Theorems.hex_e1.hex_7e.Thm_GlobalTheory_TwoPoint_separate_complex
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_e3.hex_ff.Thm_GlobalTheory_AffineThickening_Lifts_mul_zero
import Theorems.hex_03.hex_cc.Thm_GlobalTheory_AmplePull_ampleAt_pull
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_9f.hex_89.Thm_GlobalTheory_BaseChangeVariety_baseChange_props
import Theorems.hex_a1.hex_97.Thm_GlobalTheory_CechPic_cls_pull
import Theorems.hex_30.hex_d1.Thm_GlobalTheory_DeRham_IsPolForm_pull
import Theorems.hex_e9.hex_39.Thm_GlobalTheory_FamSiegel_baseChange
import Theorems.hex_f0.hex_d0.Thm_GlobalTheory_FinEt_IsSplitOfRank_of_isPullback
import Theorems.hex_74.hex_a4.Thm_GlobalTheory_FormalPoint_IsPointOf_pull
import Theorems.hex_24.hex_06.Thm_GlobalTheory_FrameBiextId_hA
import Theorems.hex_c6.hex_bb.Thm_GlobalTheory_GtBaseChange_HasWeight_baseChange
import Theorems.hex_86.hex_2e.Thm_GlobalTheory_HermLB_IsArithHeight_closedPoint
import Theorems.hex_c8.hex_04.Thm_GlobalTheory_HilbertSamuel_Data_IntegralBound_baseChange
import Theorems.hex_7f.hex_bd.Thm_GlobalTheory_HilbertSamuel_Geo_Positivity_baseChange
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_f8.hex_ff.Thm_GlobalTheory_IsAffineQuotient_of_isPullback
import Theorems.hex_ba.hex_1d.Thm_GlobalTheory_IsBicharacter_baseChange
import Theorems.hex_19.hex_aa.Thm_GlobalTheory_IsBig_tens
import Theorems.hex_f4.hex_9c.Thm_GlobalTheory_IsPerfectBicharacter_baseChange
import Theorems.hex_d6.hex_99.Thm_GlobalTheory_IsQuasiRegularSeq_baseChange
import Theorems.hex_57.hex_89.Thm_GlobalTheory_IsSymplecticBasis_baseChange
import Theorems.hex_22.hex_14.Thm_GlobalTheory_KS_InvHom_pull
import Theorems.hex_18.hex_bc.Thm_GlobalTheory_KerPow_LocGen_baseChange
import Theorems.hex_3d.hex_69.Thm_GlobalTheory_LocLift_HasLifts_lift
import Theorems.hex_c7.hex_b9.Thm_GlobalTheory_ModFam_IsLev_pull
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_fd.hex_91.Thm_GlobalTheory_PolSpread_GrpModel_baseChange
import Theorems.hex_4d.hex_61.Thm_GlobalTheory_PosThrough_one_le_interNumRed
import Theorems.hex_6d.hex_be.Thm_GlobalTheory_PsiScalIn_key
import Theorems.hex_61.hex_8a.Thm_GlobalTheory_PureType_IsHomFamily_baseChange
import Theorems.hex_2b.hex_c3.Thm_GlobalTheory_RatPointConn_of_isPullback
import Theorems.hex_2c.hex_d9.Thm_GlobalTheory_Reg_Reframe_baseChange
import Theorems.hex_bd.hex_1d.Thm_GlobalTheory_SS_FrobSub_Raises_pull
import Theorems.hex_ac.hex_71.Thm_GlobalTheory_SW_TransComp_key
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_a3.hex_ac.Thm_GlobalTheory_SegreCoord_Loc_baseChange
import Theorems.hex_a2.hex_5d.Thm_GlobalTheory_Specialise_Specializes_of_isPullback
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_90.hex_26.Thm_GlobalTheory_TorsionLift_Im_pull
import Theorems.hex_e0.hex_ee.Thm_GlobalTheory_TorsionLift_Tp_pull
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_04.hex_a9.Thm_GlobalTheory_TwistTop_Refines_pull
import Theorems.hex_a2.hex_06.Thm_GlobalTheory_UU_IsWt_pull
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_VB_IsVB_pullback
import Theorems.hex_4d.hex_74.Thm_GlobalTheory_ValNe_val_ofSec_ne_zero_iff
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_5e.hex_47.Thm_GlobalTheory_Weight_IsConj_pull
import Theorems.hex_71.hex_0b.Thm_GlobalTheory_Weight_IsConj_tens
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_6f.hex_ce.Thm_GlobalTheory_ZM_Coord_baseChange
import Theorems.hex_5b.hex_42.Thm_GlobalTheory_ZM_IsGaloisCover_of_isPullback
import Theorems.hex_d6.hex_97.Thm_GlobalTheory_isBig_of_smul_cls_eq_add_ampleAt
import Theorems.hex_e0.hex_41.Thm_GlobalTheory_secClosed_closedPoint
import Theorems.hex_b4.hex_31.Thm_GlobalTheory_section_eq_of_point_eq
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
import Theorems.hex_16.hex_91.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_ArcWit_baseChange
import Theorems.hex_80.hex_bb.Thm_ReciprocityTheory_ChartRestriction_G_I2_DimC_key
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_a9.hex_70.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isLB_pull
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1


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
open CategoryTheory AlgebraicGeometry TopologicalSpace Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory GlobalTheory.CechPic GlobalTheory.Vanishing GlobalTheory.CompHS GlobalTheory.HSApp GlobalTheory.Cartier
open GlobalTheory GlobalTheory.TwoPoint
namespace GlobalTheory.TwoPoint
theorem _root_.solution (hS : SeparatesOnSmooth) (hNN : GlobalTheory.Published.NefNumerics)
    (F : Type) [Field F] (σ : F →+* ℂ) (Y : Scheme.{0}) (p : Y ⟶ Sp F) (D : ℕ) [SmoothOfRelativeDimension D p]
    (hp : IsProjOver p) (hc : GeometricallyConnected p) (hD : 1 ≤ D) (K : CanonLB p D) (N N' B N₁ N₂ : LB Y)
    (hN : N.IsLB) (hN' : N'.IsLB) (hB : B.IsLB) (h₁ : N₁.IsLB) (h₂ : N₂.IsLB) (a m : ℕ)
    (hNn : letI := algebraΓOfHom p; IsNef F N) (hN'n : letI := algebraΓOfHom p; IsNef F N')
    (hN₂n : letI := algebraΓOfHom p; IsNef F N₂) (hm : (D + 2).choose 2 ≤ m) (ha : 0 < a)
    (hdec : a • cls N hN = cls N₁ h₁ + cls N₂ h₂) (hBc : cls B hB = m • cls N hN + cls N' hN')
    (z : Fin 2 → (Sp ℂ ⟶ Y)) (hz : z 0 ≠ z 1) (hzp : ∀ j, z j ≫ p = spMap σ) (hzA : ∀ j s, AmpleAt N₁ (z j s))
    (k : Fin 2 → (tens K.bundle B).ι) (hk : ∀ j, ⊤ ≤ z j ⁻¹ᵁ (tens K.bundle B).U (k j)) (c : Fin 2 → ℂ)
    (hc0 : ∀ j, c j ≠ 0) :
    ¬ ∀ g : H0 p (tens K.bundle B) ⊤, ∑ j, c j * H0.val (z j) (k j) le_top (hk j) g = 0 := by
  intro h
  letI : Algebra F ℂ := σ.toAlgebra
  let π := pullback.fst p (spMap (algebraMap F ℂ))
  let q := pullback.snd p (spMap (algebraMap F ℂ))
  have H : IsPullback π q p (spMap (algebraMap F ℂ)) := IsPullback.of_hasPullback _ _
  obtain ⟨hXi, hXn, hsm, hq, -⟩ := BaseChangeVariety.baseChange_props F ℂ Y _ p q π D H hp hc
  haveI := hXi; haveI := hXn; haveI := hsm
  haveI : IsAffineHom π := MorphismProperty.of_isPullback (P := @IsAffineHom) H.flip inferInstance
  let zC : Fin 2 → (Sp ℂ ⟶ pullback p (spMap (algebraMap F ℂ))) := fun j =>
    H.lift (z j) (𝟙 _) (by rw [hzp j, Category.id_comp])
  have hz₁ : ∀ j, zC j ≫ π = z j := fun j => H.lift_fst _ _ _
  have hz₂ : ∀ j, zC j ≫ q = 𝟙 _ := fun j => H.lift_snd _ _ _
  let s₀ : Sp ℂ := IsLocalRing.closedPoint ℂ
  have hπx : ∀ j, π (zC j s₀) = z j s₀ := fun j => congrArg (fun g => g s₀) (hz₁ j)
  letI := algebraΓOfHom q
  have hNC := LB.isLB_pull hN π
  have hA : ∀ j, AmpleAt (N₁.pull π) (zC j s₀) := fun j =>
    AmplePull.ampleAt_pull Y _ π N₁ h₁ _ (by rw [hπx]; exact hzA j s₀)
  have hNnC : IsNef ℂ (N.pull π) := nef_pull hNN p q π hp hq N hNn
  have hN₂C : IsNef ℂ (N₂.pull π) := nef_pull hNN p q π hp hq N₂ hN₂n
  have hcl : a • cls (N.pull π) hNC = cls (N₁.pull π) (LB.isLB_pull h₁ π) + cls (N₂.pull π) (LB.isLB_pull h₂ π) := by
    rw [cls_pull hN, cls_pull h₁, cls_pull h₂, ← map_nsmul, hdec, map_add]
  have hbig : IsBig ℂ (N.pull π) :=
    isBig_of_smul_cls_eq_add_ampleAt hNN ℂ _ q hq _ _ _ hNC _ _ a (zC 0 s₀) hNnC ha hcl (hA 0) hN₂C
  have hpos := fun j => GlobalTheory.PosThrough.one_le_interNumRed hNN ℂ _ q hq _ _ _ hNC _ _ a (zC j s₀) hNnC ha hcl (hA j) hN₂C
  have hcB : cls (B.pull π) (LB.isLB_pull hB π) =
      m • cls (N.pull π) hNC + cls (N'.pull π) (LB.isLB_pull hN' π) := by
    rw [cls_pull hB, cls_pull hN, cls_pull hN', hBc, map_add, map_nsmul]
  have hpt : ∀ (W : Scheme.{0}) (y : Sp ℂ ⟶ W) (O : W.Opens), y s₀ ∈ O → ⊤ ≤ y ⁻¹ᵁ O := by
    intro W y O hs t _
    rw [Subsingleton.elim t s₀]
    exact hs
  have hkM : ∀ j, ⊤ ≤ (zC j ≫ π) ⁻¹ᵁ (tens K.bundle B).U (k j) := fun j => by rw [hz₁]; exact hk j
  have hk₁ : ∀ j, ⊤ ≤ zC j ⁻¹ᵁ (tens (K.bundle.pull π) (B.pull π)).U (pIdx _ π (k j).1, pIdx B π (k j).2) :=
    fun j => hpt _ _ _ ⟨mem_pIdx.2 (hkM j trivial).1, mem_pIdx.2 (hkM j trivial).2⟩
  have hk₂ : ∀ j, ⊤ ≤ zC j ⁻¹ᵁ ((tens K.bundle B).pull π).U (pIdx _ π (k j)) :=
    fun j => hpt _ _ _ (mem_pIdx.2 (hkM j trivial))
  have hne : zC 0 s₀ ≠ zC 1 s₀ := fun e => hz (by
    rw [← hz₁, ← hz₁ 1, GlobalTheory.section_eq_of_point_eq ℂ _ q _ _ (hz₂ 0) (hz₂ 1) e])
  obtain ⟨s, hs⟩ := separate_complex hS hNN _ q D hq hD (CanonLB.baseChange H K) (N.pull π) (N'.pull π) (B.pull π)
    hNC _ _ m (zC 0 s₀) (zC 1 s₀) (GlobalTheory.secClosed_closedPoint ℂ _ q _ hq (hz₂ 0))
    (GlobalTheory.secClosed_closedPoint ℂ _ q _ hq (hz₂ 1)) hne hNnC hbig (nef_pull hNN p q π hp hq N' hN'n) hm
    (fun Z e hZ hx he hd => hx.elim (fun hx => hpos 0 Z e hZ hx he hd) fun hx => hpos 1 Z e hZ hx he hd) hcB
  obtain ⟨g', hg'⟩ := exists_val_eq_tens_pull q π K.isLB hB (H0.ofSec q ⊤ s)
  have key := sum_val_pull_eq_zero p D hp hc hD (isLB_tens K.isLB hB) zC hz₂ k hkM hk₂ c (fun g => by
    rw [← h g]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hv : ∀ {y y' : Sp ℂ ⟶ Y} (_ : y = y') (hy : ⊤ ≤ y ⁻¹ᵁ (tens K.bundle B).U (k j))
        (hy' : ⊤ ≤ y' ⁻¹ᵁ (tens K.bundle B).U (k j)),
        H0.val y (k j) le_top hy g = H0.val y' (k j) le_top hy' g := by
      rintro y _ rfl _ _
      rfl
    exact congrArg (c j * ·) (hv (hz₁ j) (hkM j) (hk j))) g'
  rw [Fin.sum_univ_two, hg' (zC 0) (k 0) (hk₁ 0) (hk₂ 0), hg' (zC 1) (k 1) (hk₁ 1) (hk₂ 1)] at key
  have hv := fun j => GlobalTheory.ValNe.val_ofSec_ne_zero_iff ℂ _ q _ s (zC j) _ (hk₁ j)
  rcases hs with ⟨h0, h1⟩ | ⟨h1, h0⟩
  · have e := not_not.1 (mt (hv 1).1 h1)
    exact mul_ne_zero (hc0 0) ((hv 0).2 h0) (by
      have := key
      erw [e, mul_zero, add_zero] at this
      exact this)
  · have e := not_not.1 (mt (hv 0).1 h0)
    exact mul_ne_zero (hc0 1) ((hv 1).2 h1) (by
      have := key
      erw [e, mul_zero, zero_add] at this
      exact this)
end GlobalTheory.TwoPoint
