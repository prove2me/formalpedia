-- Prove2me | solution 1 for GlobalTheory.RealMult.SpanDual.dualLat_le_span_values
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T03:49:35.641733+00:00
-- url     : https://prove2.me/submissions/a9635bc2-e85b-45ab-9a36-3ff0b5ecbb8b

import Mathlib
import Definitions.hex_85.hex_1a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsHolFormConst_58064b724eb41eb4
import Definitions.hex_6b.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeRealMultiplicationSpan
import Theorems.hex_9f.hex_91.Thm_GlobalTheory_RealMult_SpanDual_exists_im_ne_zero
import Theorems.hex_18.hex_6f.Thm_GlobalTheory_RealMult_SpanDual_isIntegral_of_stab
import Theorems.hex_09.hex_8d.Thm_GlobalTheory_RealMult_SpanDual_dualLat_le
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
theorem _root_.solution : ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (𝔠 : FracId F) (c : 𝔠.elt), IsTotPos (c : F) →
    ∀ (Λ : Submodule ℤ (Fin (Module.finrank ℚ F) → ℂ)) (e : Fin (Module.finrank ℚ F) ≃ (F →+* ℝ)) (h : Fin (Module.finrank ℚ F) → ℝ),
    (∀ (a : 𝓞 F) (l : Fin (Module.finrank ℚ F) → ℂ), l ∈ Λ → (fun j ↦ (e j (a : F) : ℂ) * l j) ∈ Λ) →
    DiscreteTopology Λ → Submodule.span ℝ (Λ : Set (Fin (Module.finrank ℚ F) → ℂ)) = ⊤ → (∀ j, 0 < h j) →
    ∀ P : Λ → Λ → F, (∀ l l' : Λ, P l l' = -P l' l) → (∀ l₁ l₂ l' : Λ, P (l₁ + l₂) l' = P l₁ l' + P l₂ l') →
      (∀ (a : 𝓞 F) (l l' al : Λ), (al : Fin (Module.finrank ℚ F) → ℂ) = (fun j ↦ (e j (a : F) : ℂ) * (l : Fin (Module.finrank ℚ F) → ℂ) j) →
        P al l' = (a : F) * P l l') →
      (∀ l l' : Λ, (∑ j, (h j : ℂ) * ((l : Fin (Module.finrank ℚ F) → ℂ) j * starRingEnd ℂ ((l' : Fin (Module.finrank ℚ F) → ℂ) j))).im =
        2 * ((Algebra.trace ℚ F ((c : F) * P l l') : ℚ) : ℝ)) →
      (∀ l l' : Λ, P l l' ∈ dualLat 𝔠) →
    (∀ x : Fin (Module.finrank ℚ F) → ℂ, (∀ l : Λ, ∃ n : ℤ,
      (∑ j, (h j : ℂ) * (x j * starRingEnd ℂ ((l : Fin (Module.finrank ℚ F) → ℂ) j))).im = 2 * n) →
      ∀ a : 𝓞 F, (∀ d : 𝔠.elt, ∃ b : 𝓞 F, a • d = b • c) → (fun j ↦ (e j (a : F) : ℂ) * x j) ∈ Λ) →
    ∀ t ∈ dualLat 𝔠, t ∈ Submodule.span (𝓞 F) {t | ∃ l l' : Λ, t = P l l'} := by
  intro F _ _ _ 𝔠 c hc Λ e h hΛa hdisc hspan hpos P _hanti _hadd hlin htr hdual hker
  have hn : 0 < Module.finrank ℚ F := Module.finrank_pos
  have hc0 : (c : F) ≠ 0 := fun h0 ↦ by
    have := hc (e ⟨0, hn⟩); rw [h0, map_zero] at this; exact lt_irrefl _ this

  have hb : ∀ (s : F) (l₀ l : Λ),
      (∑ j, (h j : ℂ) * (((e j s : ℂ) * (l₀ : Fin (Module.finrank ℚ F) → ℂ) j) *
        starRingEnd ℂ ((l : Fin (Module.finrank ℚ F) → ℂ) j))).im =
        2 * ((Algebra.trace ℚ F ((c : F) * s * P l₀ l) : ℚ) : ℝ) := by
    intro s l₀ l
    obtain ⟨m, hm0, hmint⟩ :=
      ((IsFractionRing.isAlgebraic_iff ℤ ℚ F).mpr (Algebra.IsAlgebraic.isAlgebraic s)).exists_integral_multiple
    let a : 𝓞 F := ⟨m • s, hmint⟩
    have ha : (a : F) = (m : F) * s := by simp [a, zsmul_eq_mul]
    have hal : (fun j ↦ (e j (a : F) : ℂ) * (l₀ : Fin (Module.finrank ℚ F) → ℂ) j) ∈ Λ := hΛa a l₀ l₀.2
    have h1 := htr ⟨_, hal⟩ l
    rw [hlin a l₀ l ⟨_, hal⟩ rfl] at h1
    have e1 : (∑ j, (h j : ℂ) * (((⟨_, hal⟩ : Λ) : Fin (Module.finrank ℚ F) → ℂ) j *
          starRingEnd ℂ ((l : Fin (Module.finrank ℚ F) → ℂ) j))) =
        ((m : ℝ) : ℂ) * ∑ j, (h j : ℂ) * (((e j s : ℂ) * (l₀ : Fin (Module.finrank ℚ F) → ℂ) j) *
          starRingEnd ℂ ((l : Fin (Module.finrank ℚ F) → ℂ) j)) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [ha, map_mul, map_intCast]; push_cast; ring
    have e2 : Algebra.trace ℚ F ((c : F) * ((a : F) * P l₀ l)) =
        (m : ℚ) * Algebra.trace ℚ F ((c : F) * s * P l₀ l) := by
      rw [ha, show (c : F) * ((m : F) * s * P l₀ l) = (m : ℚ) • ((c : F) * s * P l₀ l) by
        rw [Algebra.smul_def, map_intCast]; ring, map_smul, smul_eq_mul]
    rw [e1, e2, Complex.im_ofReal_mul] at h1
    push_cast at h1
    have hm : (m : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hm0
    apply mul_left_cancel₀ hm
    rw [h1]; ring
  set N := Submodule.span (𝓞 F) {t | ∃ l l' : Λ, t = P l l'} with hNdef
  have hN : N ≤ dualLat 𝔠 := Submodule.span_le.mpr (by rintro _ ⟨l, l', rfl⟩; exact hdual l l')
  have hN0 : N ≠ ⊥ := by
    obtain ⟨l, hl, l', hl', hne⟩ := exists_im_ne_zero hn Λ hspan h hpos
    intro hbot
    have hmem : P ⟨l, hl⟩ ⟨l', hl'⟩ ∈ N := Submodule.subset_span ⟨_, _, rfl⟩
    rw [hbot, Submodule.mem_bot] at hmem
    apply hne
    have := htr ⟨l, hl⟩ ⟨l', hl'⟩
    rw [hmem] at this
    simpa using this
  intro t ht
  refine dualLat_le 𝔠 c hc0 N hN0 hN (fun s hs a ha ↦ ?_) ht
  refine isIntegral_of_stab hn Λ e hspan _ (fun l₀ hl₀ ↦ ?_)
  have hx := hker (fun j ↦ (e j s : ℂ) * l₀ j) (fun l ↦ ?_) a ha
  · convert hx using 1
    funext j
    simp only [map_mul]; push_cast; ring
  · obtain ⟨m, hm⟩ := hs (P ⟨l₀, hl₀⟩ l) (Submodule.subset_span ⟨_, _, rfl⟩)
    refine ⟨m, ?_⟩
    rw [hb s ⟨l₀, hl₀⟩ l, hm]
    push_cast; ring
end GlobalTheory.RealMult.SpanDual
