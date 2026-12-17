-- Prove2me | solution 1 for PositivityTheory.ResPlug.GEndGen.isLocallyGeneratedByNonZeroDivisor_of_span_singleton
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T16:24:54.767045+00:00
-- url     : https://prove2.me/submissions/06bdc285-c3f3-4070-a131-76d47f661b9c

import Mathlib
import Definitions.hex_b1.hex_96.Def_Development_WeilBound_CoreStatements_ResolutionCharZero_PrincipalisationCharZeroBotOfEff
import Definitions.hex_27.hex_e9.Def_Development_WeilBound_CoreStatements_ResolutionCharZero_FromResIso
import Definitions.hex_ff.hex_c8.Def_Development_WeilBound_CoreStatements_ResolutionCharZero_FromResSnc
import Definitions.hex_eb.hex_d6.Def_Development_WeilBound_CoreStatements_ResolutionCharZero_RqGend
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_af.hex_7a.Thm_FunctorialResolution_EmbeddedResolution_isDomain_stalk_of_smooth
import Theorems.hex_50.hex_e8.Thm_FunctorialResolution_EmbeddedResolution_mem_support_iff_stalkIdeal_ne_top
import Theorems.hex_ea.hex_75.Thm_FunctorialResolution_EmbeddedResolution_stalkIdeal_eq_map_germ
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_98.hex_b5.Thm_GlobalTheory_Coisotropic_section_ext
import Theorems.hex_79.hex_75.Thm_GlobalTheory_FlagBundle_Mat_map_mul
import Theorems.hex_05.hex_b0.Thm_GlobalTheory_FrameBiextId_hF
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_21.hex_1c.Thm_GlobalTheory_LevelPoints_section_ext
import Theorems.hex_6d.hex_be.Thm_GlobalTheory_PsiScalIn_key
import Theorems.hex_ac.hex_71.Thm_GlobalTheory_SW_TransComp_key
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_ec.hex_60.Thm_GlobalTheory_UT_CoefVal_HV_le
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_db.hex_37.Thm_GlobalTheory_ZH_WeightBound_support
import Theorems.hex_ce.hex_5b.Thm_GlobalTheory_ZV_SegreSquare_germ_eq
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
import Theorems.hex_80.hex_bb.Thm_ReciprocityTheory_ChartRestriction_G_I2_DimC_key
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Opposite
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open PositivityTheory PositivityTheory.ResPlug PositivityTheory.ResPlug.GEndGen
open GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.SncBlowup FunctorialResolution PositivityTheory.ResPlug.WeightsCompactStabilizer PositivityTheory.ResPlug.FromRes
namespace PositivityTheory.ResPlug.GEndGen
theorem _root_.solution {k : Type} [Field k] {Y : Scheme.{0}}
    (q : Y ⟶ Spec (CommRingCat.of k)) [Smooth q] {F : Y.IdealSheafData}
    (hF : ∀ x : Y, ∃ (U : Y.affineOpens) (f : Γ(Y, U.1)), x ∈ U.1 ∧ F.ideal U = Ideal.span {f})
    (hnz : EmbeddedResolution.NonzeroOnComponents F) :
    Blowup.IsLocallyGeneratedByNonZeroDivisor F := by
  intro x
  obtain ⟨U, f, hxU, hFU⟩ := hF x
  refine ⟨U, f, hxU, ?_, hFU⟩

  have hsupp : ∀ z (hz : z ∈ U.1), Y.presheaf.germ U.1 z hz f = 0 → z ∈ F.support := by
    intro z hz h0
    rw [EmbeddedResolution.mem_support_iff_stalkIdeal_ne_top,
      EmbeddedResolution.stalkIdeal_eq_map_germ F z U hz, hFU, Ideal.map_span, Set.image_singleton]
    intro htop
    have h1 : (Y.presheaf.germ U.1 z hz).hom f = 0 := h0
    rw [h1, Ideal.span_singleton_eq_top] at htop
    exact not_isUnit_zero htop
  have hgerm : ∀ y (hy : y ∈ U.1), Y.presheaf.germ U.1 y hy f ≠ 0 := by
    intro y hy h0
    obtain ⟨W, hyW, i1, i2, hW⟩ := TopCat.Presheaf.germ_eq Y.presheaf y hy hy f 0 (by rw [h0, map_zero])
    have hWs : ∀ z ∈ W, z ∈ F.support := by
      intro z hzW
      refine hsupp z (i1.le hzW) ?_
      rw [← Y.presheaf.germ_res_apply i1 z hzW f, hW, map_zero, map_zero]
    obtain ⟨C, hC, hyC⟩ := exists_mem_irreducibleComponents_subset_of_isIrreducible ({y} : Set Y)
      isIrreducible_singleton
    have hnC := hnz C hC
    obtain ⟨z, hzC, hz⟩ := Set.not_subset.mp hnC
    obtain ⟨w, hwC, hw1, hw2⟩ := hC.1.2 ((F.support : Set Y)ᶜ) (W : Set Y) F.support.2.isOpen_compl W.2
      ⟨z, hzC, hz⟩ ⟨y, hyC rfl, hyW⟩
    exact hw1 (hWs w hw2)
  have key : ∀ g : Γ(Y, U.1), f * g = 0 → g = 0 := by
    intro g hg
    apply TopCat.Presheaf.section_ext Y.sheaf U.1 g 0
    intro y hy
    have := EmbeddedResolution.isDomain_stalk_of_smooth q y
    have h2 : Y.presheaf.germ U.1 y hy f * Y.presheaf.germ U.1 y hy g = 0 := by
      rw [← map_mul, hg, map_zero]
    rw [map_zero]
    exact (mul_eq_zero.mp h2).resolve_left (hgerm y hy)
  rw [mem_nonZeroDivisors_iff]
  exact ⟨key, fun g hg => key g (by rw [mul_comm]; exact hg)⟩
end PositivityTheory.ResPlug.GEndGen
