-- Prove2me | solution 1 for GlobalTheory.Proof.flat_form_mul_pull_zero_section.mulN_part
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T12:08:18.374832+00:00
-- url     : https://prove2.me/submissions/6d9f0c99-4e64-495d-b5db-8e78a73b874f

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_6e.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatFormMulPullZeroSection
import Theorems.hex_34.hex_c3.Thm_GlobalTheory_Proof_flat_form_mul_pull_zero_section_flat_mulN
import Theorems.hex_cf.hex_00.Thm_GlobalTheory_Proof_flat_form_mul_pull_zero_section_symp_smul
import Theorems.hex_d6.hex_fa.Thm_GlobalTheory_Proof_flat_form_mul_pull_zero_section_dflat_zero_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open scoped Real ContDiff
open GlobalTheory GlobalTheory.Proof GlobalTheory.Proof.flat_form_mul_pull_zero_section
variable {g : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
namespace GlobalTheory.Proof.flat_form_mul_pull_zero_section
theorem _root_.solution (τ : E → Matrix (Fin g) (Fin g) ℂ) (n : ℤ) (P : Pt E g) :
    pull (mulN n) (om0 τ) P = ((n : ℝ) ^ 2) • om0 τ P := by
  by_cases hn : n = 0
  · subst hn
    have hm : (mulN 0 : Pt E g → Pt E g) =
        ⇑((ContinuousLinearMap.inl ℝ E (Fin g → ℂ)).comp
          (ContinuousLinearMap.fst ℝ E (Fin g → ℂ))) := by
      funext Q; simp [mulN]
    have hd : fderiv ℝ (mulN 0 : Pt E g → Pt E g) P =
        (ContinuousLinearMap.inl ℝ E (Fin g → ℂ)).comp
          (ContinuousLinearMap.fst ℝ E (Fin g → ℂ)) := by
      rw [hm]; exact ContinuousLinearMap.fderiv _
    ext v
    simp only [pull, om0, hd, ContinuousAlternatingMap.compContinuousLinearMap_apply,
      ContinuousAlternatingMap.smul_apply]
    have hc : (⇑(dflat τ (mulN 0 P)) ∘ ⇑((ContinuousLinearMap.inl ℝ E (Fin g → ℂ)).comp
        (ContinuousLinearMap.fst ℝ E (Fin g → ℂ))) ∘ v) = 0 := by
      funext i; simp [mulN, dflat_zero_apply]
    rw [hc, ContinuousAlternatingMap.map_zero]; simp
  · have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
    let L : Pt E g →L[ℝ] Pt E g := (ContinuousLinearMap.fst ℝ E (Fin g → ℂ)).prod
      ((n : ℝ) • ContinuousLinearMap.snd ℝ E (Fin g → ℂ))
    let L' : Pt E g →L[ℝ] Pt E g := (ContinuousLinearMap.fst ℝ E (Fin g → ℂ)).prod
      ((n : ℝ)⁻¹ • ContinuousLinearMap.snd ℝ E (Fin g → ℂ))
    let e : Pt E g ≃L[ℝ] Pt E g := ContinuousLinearEquiv.equivOfInverse L L'
      (fun Q => by ext <;> simp [L, L', smul_smul, hn'])
      (fun Q => by ext <;> simp [L, L', smul_smul, hn'])
    have hm : (mulN n : Pt E g → Pt E g) = ⇑e := by
      funext Q
      simp [e, L, mulN, ContinuousLinearEquiv.equivOfInverse, Int.cast_smul_eq_zsmul]
    have hd : fderiv ℝ (mulN n : Pt E g → Pt E g) P = (e : Pt E g →L[ℝ] Pt E g) := by
      rw [hm]; exact e.fderiv
    have hf : flat τ ∘ ⇑e = (n : ℝ) • flat τ := by
      funext Q; rw [Function.comp_apply, ← hm, flat_mulN]; rfl
    have key : (dflat τ (mulN n P)).comp (e : Pt E g →L[ℝ] Pt E g) = (n : ℝ) • dflat τ P := by
      have h1 := e.comp_right_fderiv (f := flat τ) (x := P)
      rw [hf, fderiv_const_smul_field] at h1
      rw [hm]
      exact h1.symm
    have hk : ∀ u, dflat τ (mulN n P) (fderiv ℝ (mulN n) P u) = (n : ℝ) • dflat τ P u := by
      intro u
      rw [hd]
      exact congrArg (fun M : Pt E g →L[ℝ] Fl g => M u) key
    ext v
    simp only [pull, om0, ContinuousAlternatingMap.compContinuousLinearMap_apply,
      ContinuousAlternatingMap.smul_apply, smul_eq_mul]
    have hc : (⇑(dflat τ (mulN n P)) ∘ ⇑(fderiv ℝ (mulN n) P) ∘ v) =
        fun i => (n : ℝ) • dflat τ P (v i) := funext fun i => hk (v i)
    rw [hc, symp_smul]; rfl
end GlobalTheory.Proof.flat_form_mul_pull_zero_section
