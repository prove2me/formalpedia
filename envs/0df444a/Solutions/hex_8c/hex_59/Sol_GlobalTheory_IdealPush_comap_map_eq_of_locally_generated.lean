-- Prove2me | solution 1 for GlobalTheory.IdealPush.comap_map_eq_of_locally_generated
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-11T05:01:20.433922+00:00
-- url     : https://prove2.me/submissions/b6a2fa18-734c-482d-99f4-58d3e0444272

import Mathlib
import Definitions.hex_8d.hex_38.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_BlowPolSt
import Definitions.hex_d3.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SectionsGenerateIdealAlongComapOfTwisted
import Definitions.hex_99.hex_84.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ComapMapEqOfLocallyGenerated
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_a5.hex_de.Thm_Formalism_MainNotions_UnusedSlot33_HK_span_le
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_c3.hex_5d.Thm_GlobalTheory_DiffVanish_comap
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_4d.hex_69.Thm_GlobalTheory_DominatesStalk_comap
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_6e.hex_97.Thm_GlobalTheory_GenericFreeness_HasBasisAway_comap
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_8c.hex_e6.Thm_GlobalTheory_LocM_NatCorr_trans
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_e0.hex_83.Thm_GlobalTheory_ProjBlowup_appLE_mem_ideal_comap
import Theorems.hex_c8.hex_56.Thm_GlobalTheory_ProjBlowup_mem_ideal_of_locally
import Theorems.hex_6d.hex_be.Thm_GlobalTheory_PsiScalIn_key
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_5d.hex_b4.Thm_GlobalTheory_Specialise_Specializes_change
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_01.hex_51.Thm_GlobalTheory_ZH_TorsionValue_mem_ker
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_cb.hex_e7.Thm_P2M_GlobalTheory_Cartier_app_subscheme__eq_zero_iff_d10420bb44b5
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
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField IsLocalRing TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R Formalism.L2.Pj
open GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.TorRef
open GlobalTheory GlobalTheory.IdealPush
namespace GlobalTheory.IdealPush
theorem _root_.solution {Z S : Scheme.{0}} (ρ : Z ⟶ S) [QuasiCompact ρ]
    (I : Z.IdealSheafData)
    (hsurj : ∀ U : S.affineOpens, Function.Surjective (ρ.app U.1).hom)
    (hloc : ∀ y : Z, ∃ (U : S.affineOpens) (B : Z.affineOpens) (hB : B.1 ≤ ρ ⁻¹ᵁ U.1)
      (T : Set Γ(Z, ρ ⁻¹ᵁ U.1)), y ∈ B.1 ∧
      (∀ t ∈ T, ∀ (A : Z.affineOpens) (hA : A.1 ≤ ρ ⁻¹ᵁ U.1), resG Z hA t ∈ I.ideal A) ∧
      I.ideal B = Ideal.span (resG Z hB '' T)) :
    (I.map ρ).comap ρ = I := by
  refine le_antisymm (Scheme.IdealSheafData.comap_map_le _ _) ?_
  have key : ∀ (U : S.affineOpens) (B : Z.affineOpens) (hB : B.1 ≤ ρ ⁻¹ᵁ U.1)
      (t : Γ(Z, ρ ⁻¹ᵁ U.1)),
      (∀ (A : Z.affineOpens) (hA : A.1 ≤ ρ ⁻¹ᵁ U.1), resG Z hA t ∈ I.ideal A) →
      resG Z hB t ∈ ((I.map ρ).comap ρ).ideal B := by
    intro U B hB t ht
    obtain ⟨h, rfl⟩ := hsurj U t
    have hh : h ∈ (I.map ρ).ideal U := by
      rw [Scheme.IdealSheafData.map, Scheme.Hom.ker_apply, RingHom.mem_ker, Scheme.Hom.comp_app]
      change (I.subschemeι.app (ρ ⁻¹ᵁ U.1)).hom ((ρ.app U.1).hom h) = 0
      exact (GlobalTheory.Cartier.app_subschemeι_eq_zero_iff I _).2 ht
    exact GlobalTheory.ProjBlowup.appLE_mem_ideal_comap (I.map ρ) ρ U B hB hh
  rw [Scheme.IdealSheafData.le_def]
  intro A a ha
  refine GlobalTheory.ProjBlowup.mem_ideal_of_locally _ A a fun y hy => ?_
  obtain ⟨U, B, hB, T, hyB, hT, hspan⟩ := hloc y
  obtain ⟨_, ⟨B', hB', rfl⟩, hyB', hB'le⟩ :=
    Z.isBasis_affineOpens.exists_subset_of_mem_open (show y ∈ A.1 ⊓ B.1 from ⟨hy, hyB⟩)
      (A.1 ⊓ B.1).isOpen
  have e1 : B' ≤ A.1 := fun x hx => (hB'le hx).1
  have e2 : (⟨B', hB'⟩ : Z.affineOpens) ≤ B := fun x hx => (hB'le hx).2
  refine ⟨⟨B', hB'⟩, e1, hyB', ?_⟩
  have hIB : I.ideal B ≤ ((I.map ρ).comap ρ).ideal B := by
    rw [hspan, Ideal.span_le]
    rintro _ ⟨t, ht, rfl⟩
    exact key U B hB t (hT t ht)
  have h1 : resG Z e1 a ∈ I.ideal ⟨B', hB'⟩ :=
    I.ideal_le_comap_ideal (U := ⟨B', hB'⟩) (V := A) e1 ha
  rw [← I.map_ideal e2] at h1
  refine (Ideal.map_le_iff_le_comap.2 ?_) h1
  exact hIB.trans (((I.map ρ).comap ρ).ideal_le_comap_ideal e2)
end GlobalTheory.IdealPush
