-- Prove2me | solution 1 for GlobalTheory.hilbert_schur_selfAdjoint
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T06:53:58.90906+00:00
-- url     : https://prove2.me/submissions/67b15e46-03f8-44b5-b35e-c89b338503d9

import Mathlib
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_64.hex_e1.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_ModularCharacterEqOneOnExpHermitian
import Definitions.hex_4b.hex_85.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_HilbertSchurUnitaryIrreducibleScalar
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
import Theorems.hex_87.hex_ea.Thm_Reformulated_AutPerF_PFlat_coe_smul
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_e3.hex_90.Thm_Reformulated_AutPerF_tateModule_coe_smul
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
open Formalism.MainNotions.S Matrix MeasureTheory
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (G : Type) (π : G → (H →L[ℂ] H))
    (hirr : ∀ S : Submodule ℂ H, IsClosed (S : Set H) → (∀ g, ∀ v ∈ S, π g v ∈ S) → S = ⊥ ∨ S = ⊤)
    (A : H →L[ℂ] H) (hA : IsSelfAdjoint A) (hc : ∀ g, π g * A = A * π g) :
    ∃ c : ℂ, A = c • (1 : H →L[ℂ] H) := by
  have hsub : (spectrum ℝ A).Subsingleton := by
    have key : ∀ a ∈ spectrum ℝ A, ∀ b ∈ spectrum ℝ A, ¬ a < b := by
      intro a ha b hb hab
      set m : ℝ := (a + b) / 2 with hm
      let f : ℝ → ℝ := fun x => max (m - x) 0
      let g : ℝ → ℝ := fun x => max (x - m) 0
      have hf : Continuous f := by fun_prop
      have hg : Continuous g := by fun_prop
      have hfg : cfc f A * cfc g A = 0 := by
        rw [← cfc_mul f g A hf.continuousOn hg.continuousOn]
        have : (fun x => f x * g x) = (0 : ℝ → ℝ) := by
          funext x
          simp only [f, g, Pi.zero_apply]
          rcases le_total x m with h | h
          · rw [max_eq_right (by linarith : x - m ≤ 0), mul_zero]
          · rw [max_eq_right (by linarith : m - x ≤ 0), zero_mul]
        rw [this, cfc_zero]
      have hne : ∀ (k : ℝ → ℝ), Continuous k → ∀ x ∈ spectrum ℝ A, k x ≠ 0 → cfc k A ≠ 0 := by
        intro k hk x hx hkx h0
        have h1 : cfc k A = cfc (0 : ℝ → ℝ) A := by rw [h0, cfc_zero]
        exact hkx (eqOn_of_cfc_eq_cfc h1 hk.continuousOn continuousOn_const hA hx)
      have hf0 : cfc f A ≠ 0 := hne f hf a ha (by
        have : 0 < m - a := by rw [hm]; linarith
        simp only [f]; rw [max_eq_left this.le]; exact this.ne')
      have hg0 : cfc g A ≠ 0 := hne g hg b hb (by
        have : 0 < b - m := by rw [hm]; linarith
        simp only [g]; rw [max_eq_left this.le]; exact this.ne')
      have hcomm : ∀ x, Commute (cfc f A) (π x) := fun x =>
        hA.commute_cfc (show Commute A (π x) from (hc x).symm) f
      rcases hirr (LinearMap.ker (cfc f A : H →L[ℂ] H).toLinearMap) (cfc f A).isClosed_ker (by
        intro x v hv
        have hv' : cfc f A v = 0 := hv
        show cfc f A (π x v) = 0
        have := congrArg (fun T : H →L[ℂ] H => T v) (hcomm x).eq
        simp only [ContinuousLinearMap.mul_apply] at this
        rw [this, hv', map_zero]) with h | h
      · apply hg0
        ext v
        have : cfc g A v ∈ LinearMap.ker (cfc f A : H →L[ℂ] H).toLinearMap := by
          show cfc f A (cfc g A v) = 0
          have := congrArg (fun T : H →L[ℂ] H => T v) hfg
          simpa using this
        rw [h] at this
        simpa using this
      · apply hf0
        ext v
        have : v ∈ LinearMap.ker (cfc f A : H →L[ℂ] H).toLinearMap := by
          rw [h]; trivial
        exact this
    intro a ha b hb
    exact le_antisymm (not_lt.1 (key b hb a ha)) (not_lt.1 (key a ha b hb))
  obtain ⟨r, hr⟩ : ∃ r : ℝ, spectrum ℝ A ⊆ {r} := by
    rcases hsub.eq_empty_or_singleton with h | ⟨r, h⟩
    · exact ⟨0, by rw [h]; exact Set.empty_subset _⟩
    · exact ⟨r, h.subset⟩
  refine ⟨r, ?_⟩
  rw [CFC.eq_algebraMap_of_spectrum_subset_singleton A r hr hA, Algebra.algebraMap_eq_smul_one,
    Complex.coe_smul]
end GlobalTheory
