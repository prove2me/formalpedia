-- Prove2me | solution 1 for GlobalTheory.RealMult.SpanDual.exists_im_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T03:39:27.467754+00:00
-- url     : https://prove2.me/submissions/d266a815-9f80-4bc7-a359-858f2063ad42

import Mathlib
import Definitions.hex_85.hex_1a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsHolFormConst_58064b724eb41eb4
import Definitions.hex_6b.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeRealMultiplicationSpan
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_e4.hex_f5.Thm_GlobalTheory_Serre_mulChar_tmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.Serre.mulChar_tmul



set_option autoImplicit false
open NumberField GlobalTheory.RealMult
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.RealMult GlobalTheory.RealMult.SpanDual
namespace GlobalTheory.RealMult.SpanDual
theorem _root_.solution {n : ℕ} (hn : 0 < n) (Λ : Submodule ℤ (Fin n → ℂ))
    (hspan : Submodule.span ℝ (Λ : Set (Fin n → ℂ)) = ⊤) (h : Fin n → ℝ) (hpos : ∀ j, 0 < h j) :
    ∃ l ∈ Λ, ∃ l' ∈ Λ, (∑ j, (h j : ℂ) * (l j * starRingEnd ℂ (l' j))).im ≠ 0 := by
  by_contra hcon
  push_neg at hcon
  let B : (Fin n → ℂ) →ₗ[ℝ] (Fin n → ℂ) →ₗ[ℝ] ℝ :=
    LinearMap.mk₂ ℝ (fun z w ↦ (∑ j, (h j : ℂ) * (z j * starRingEnd ℂ (w j))).im)
      (fun z z' w ↦ by simp [add_mul, mul_add, Finset.sum_add_distrib])
      (fun r z w ↦ by
        have : (∑ j, (h j : ℂ) * ((r • z) j * starRingEnd ℂ (w j))) =
            (r : ℂ) * ∑ j, (h j : ℂ) * (z j * starRingEnd ℂ (w j)) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp only [Pi.smul_apply, Complex.real_smul]; ring
        rw [this, Complex.im_ofReal_mul, smul_eq_mul])
      (fun z w w' ↦ by simp [add_mul, mul_add, Finset.sum_add_distrib])
      (fun r z w ↦ by
        have : (∑ j, (h j : ℂ) * (z j * starRingEnd ℂ ((r • w) j))) =
            (r : ℂ) * ∑ j, (h j : ℂ) * (z j * starRingEnd ℂ (w j)) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp only [Pi.smul_apply, Complex.real_smul, map_mul, Complex.conj_ofReal]; ring
        rw [this, Complex.im_ofReal_mul, smul_eq_mul])
  have h1 : ∀ l ∈ Λ, B l = 0 := fun l hl ↦
    LinearMap.ext_on hspan (fun w hw ↦ by simpa [B] using hcon l hl w hw)
  have h2 : B = 0 := LinearMap.ext_on hspan (fun z hz ↦ by rw [h1 z hz]; rfl)
  have h3 := congrArg (fun B : (Fin n → ℂ) →ₗ[ℝ] (Fin n → ℂ) →ₗ[ℝ] ℝ ↦
    B (Pi.single ⟨0, hn⟩ 1) (Pi.single ⟨0, hn⟩ Complex.I)) h2
  simp only [B, LinearMap.mk₂_apply] at h3
  rw [Finset.sum_eq_single ⟨0, hn⟩ (fun b _ hb ↦ by simp [Pi.single_apply, hb]) (by simp)] at h3
  simp at h3
  exact (hpos ⟨0, hn⟩).ne' h3
end GlobalTheory.RealMult.SpanDual
