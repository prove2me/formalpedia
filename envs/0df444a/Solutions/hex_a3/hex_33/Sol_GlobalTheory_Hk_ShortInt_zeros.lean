-- Prove2me | solution 1 for GlobalTheory.Hk.ShortInt.zeros
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T01:51:38.633435+00:00
-- url     : https://prove2.me/submissions/a40c57f0-82f3-449a-9dce-a17a9afe204a

import Mathlib
import Definitions.hex_40.hex_2c.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LamIdealOfNotPrimePow
import Definitions.hex_02.hex_02.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_RayClassLFunctionZeroFreeRegionStatement
import Definitions.hex_34.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_RayClassLFunctionUniqueSimpleExceptionalZeroStatement
import Definitions.hex_88.hex_61.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_RayClassFamilyPsiWithExceptionalZeroStatement
import Definitions.hex_b4.hex_37.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsRayClassLFunctionRealZeroFarFromOneStatement
import Definitions.hex_ee.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TrivialClassShortInterval
import Theorems.hex_87.hex_8e.Thm_GlobalTheory_Hk_ShortInt_one_le_ell
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_7b.hex_a7.Thm_GlobalTheory_Hk_LFamPos_positivity
import Theorems.hex_58.hex_8f.Thm_GlobalTheory_Hk_LogDerivHalf_one_le_ell
import Theorems.hex_f0.hex_46.Thm_GlobalTheory_Hk_PsiExc_one_le_ell
import Theorems.hex_f7.hex_cc.Thm_GlobalTheory_Hk_ZeroFree_one_le_ell
import Theorems.hex_13.hex_6b.Thm_GlobalTheory_T_exists_rayClassLFunction_real_zero_far_from_one
import Theorems.hex_7b.hex_d0.Thm_GlobalTheory_T_rayClassLFunction_unique_simple_exceptional_zero
import Theorems.hex_ea.hex_75.Thm_GlobalTheory_T_rayClassLFunction_zero_free_region
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
open Complex ArithmeticFunction MeasureTheory Filter Topology NumberField GlobalTheory.Hk GlobalTheory.Mem
open scoped Classical
open GlobalTheory GlobalTheory.Hk GlobalTheory.Hk.ShortInt
namespace GlobalTheory.Hk.ShortInt
theorem _root_.solution : ∃ c₀ A c : ℝ, 0 < c₀ ∧ c₀ ≤ 1 / 20 ∧ 0 < A ∧ 0 < c ∧ c ≤ 1 ∧ ∀ 𝓕 : LFam,
    ∃ Z : AddChar 𝓕.G ℂ → Finset ℝ, (∀ χ, 𝓕.ExcZ χ c₀ (Z χ)) ∧
      (∀ χ ψ β β', β ∈ Z χ → β' ∈ Z ψ → χ = ψ ∧ β = β') ∧
      ∀ χ, ∀ β ∈ Z χ, 3 / 4 ≤ β ∧ c / 𝓕.B ^ A ≤ 1 - β := by
  obtain ⟨c4, hc4, h4⟩ := GlobalTheory.T.rayClassLFunction_zero_free_region
  obtain ⟨c5, hc5, h5⟩ := GlobalTheory.T.rayClassLFunction_unique_simple_exceptional_zero
  obtain ⟨A, c9, hA, hc9, h9⟩ := GlobalTheory.T.exists_rayClassLFunction_real_zero_far_from_one
  refine ⟨min (1 / 20) (min c4 c5), A, min c9 1, by positivity, min_le_left _ _, hA, by positivity,
    min_le_right _ _, fun 𝓕 => ?_⟩
  set c₀ := min (1 / 20) (min c4 c5) with hc₀
  have h01 : c₀ ≤ 1 / 20 := min_le_left _ _
  have h04 : c₀ ≤ c4 := (min_le_right _ _).trans (min_le_left _ _)
  have h05 : c₀ ≤ c5 := (min_le_right _ _).trans (min_le_right _ _)
  have h0 : 0 < c₀ := by positivity
  have hBpos : 0 < 𝓕.B := by linarith [𝓕.B_ge]
  have key : ∀ (χ : AddChar 𝓕.G ℂ) (s : ℂ), 1 - c₀ / 𝓕.ell s.im ≤ s.re → 𝓕.F χ s = 0 →
      3 / 4 ≤ s.re ∧ χ * χ = 1 ∧ s.im = 0 := by
    intro χ s hs hF
    have hl := one_le_ell 𝓕 s.im
    have h1 : c₀ / 𝓕.ell s.im ≤ 1 / 20 := (div_le_self h0.le hl).trans h01
    have h2 : c₀ / 𝓕.ell s.im ≤ c4 / 𝓕.ell s.im := by gcongr
    have h34 : 3 / 4 ≤ s.re := by linarith
    refine ⟨h34, ?_⟩
    by_contra hne
    have := h4 𝓕 χ s h34 hF (by tauto)
    linarith
  have keyR : ∀ (χ : AddChar 𝓕.G ℂ) (β : ℝ), 1 - c₀ / 𝓕.ell 0 ≤ β → 𝓕.F χ β = 0 →
      3 / 4 ≤ β ∧ χ * χ = 1 ∧ 1 - c5 / 𝓕.ell 0 ≤ β := by
    intro χ β hβ hF
    have := key χ β (by simpa using hβ) hF
    have hl := one_le_ell 𝓕 0
    have h2 : c₀ / 𝓕.ell 0 ≤ c5 / 𝓕.ell 0 := by gcongr
    exact ⟨by simpa using this.1, this.2.1, by linarith⟩
  have uniq : ∀ (χ ψ : AddChar 𝓕.G ℂ) (β β' : ℝ), 1 - c₀ / 𝓕.ell 0 ≤ β → 𝓕.F χ β = 0 →
      1 - c₀ / 𝓕.ell 0 ≤ β' → 𝓕.F ψ β' = 0 → χ = ψ ∧ β = β' ∧ deriv (𝓕.F χ) β ≠ 0 := by
    intro χ ψ β β' h1 h2 h3 h4
    obtain ⟨a1, a2, a3⟩ := keyR χ β h1 h2
    obtain ⟨b1, b2, b3⟩ := keyR ψ β' h3 h4
    exact h5 𝓕 χ ψ β β' a2 b2 a1 b1 a3 b3 h2 h4
  have gap : ∀ (χ : AddChar 𝓕.G ℂ) (β : ℝ), 1 - c₀ / 𝓕.ell 0 ≤ β → 𝓕.F χ β = 0 →
      min c9 1 / 𝓕.B ^ A ≤ 1 - β := by
    intro χ β h1 h2
    obtain ⟨a1, a2, a3⟩ := keyR χ β h1 h2
    refine le_trans ?_ (h9 𝓕 χ β a2 a1 h2)
    gcongr
    exact min_le_left _ _
  have ex : ∀ χ : AddChar 𝓕.G ℂ, ∃ Z : Finset ℝ,
      ∀ β : ℝ, β ∈ Z ↔ (1 - c₀ / 𝓕.ell 0 ≤ β ∧ 𝓕.F χ β = 0) := by
    intro χ
    by_cases h : ∃ β : ℝ, 1 - c₀ / 𝓕.ell 0 ≤ β ∧ 𝓕.F χ β = 0
    · obtain ⟨β, h1, h2⟩ := h
      refine ⟨{β}, fun γ => ?_⟩
      rw [Finset.mem_singleton]
      constructor
      · rintro rfl; exact ⟨h1, h2⟩
      · rintro ⟨h3, h4⟩; exact (uniq χ χ γ β h3 h4 h1 h2).2.1
    · exact ⟨∅, fun γ => ⟨fun hh => by simp at hh, fun hh => absurd ⟨γ, hh⟩ h⟩⟩
  choose Z hZ using ex
  refine ⟨Z, fun χ => ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [Finset.card_le_one]
    intro a ha b hb
    rw [hZ] at ha hb
    exact (uniq χ χ a b ha.1 ha.2 hb.1 hb.2).2.1
  · intro β hβ
    rw [hZ] at hβ
    have hg := gap χ β hβ.1 hβ.2
    have : 0 < min c9 1 / 𝓕.B ^ A := by positivity
    exact ⟨hβ.1, by linarith, hβ.2, (uniq χ χ β β hβ.1 hβ.2 hβ.1 hβ.2).2.2⟩
  · intro s hs hF
    obtain ⟨_, _, him⟩ := key χ s hs hF
    have hs' : s = (s.re : ℂ) := by
      apply Complex.ext <;> simp [him]
    refine ⟨s.re, ?_, hs'⟩
    rw [hZ]
    exact ⟨by rw [him] at hs; exact hs, by rw [← hs']; exact hF⟩
  · intro χ ψ β β' h1 h2
    rw [hZ] at h1 h2
    have := uniq χ ψ β β' h1.1 h1.2 h2.1 h2.2
    exact ⟨this.1, this.2.1⟩
  · intro χ β hβ
    rw [hZ] at hβ
    exact ⟨(keyR χ β hβ.1 hβ.2).1, gap χ β hβ.1 hβ.2⟩
end GlobalTheory.Hk.ShortInt
