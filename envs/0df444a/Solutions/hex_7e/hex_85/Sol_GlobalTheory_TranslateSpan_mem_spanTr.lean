-- Prove2me | solution 1 for GlobalTheory.TranslateSpan.mem_spanTr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T12:32:56.221829+00:00
-- url     : https://prove2.me/submissions/0fbe8e22-39bb-4a44-923f-f761d329caa8

import Mathlib
import Definitions.hex_0a.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExponentialPolynomialCharSpan
import Theorems.hex_9a.hex_19.Thm_GlobalTheory_TranslateSpan_weight_diff_le
import Theorems.hex_3c.hex_70.Thm_GlobalTheory_TranslateSpan_weight_diff_lt
import Theorems.hex_c3.hex_b0.Thm_GlobalTheory_TranslateSpan_diff_ne_zero
import Theorems.hex_1f.hex_fc.Thm_GlobalTheory_TranslateSpan_diff_self_ne_zero
import Theorems.hex_d1.hex_72.Thm_GlobalTheory_TranslateSpan_spanTr_diff_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open GlobalTheory GlobalTheory.TranslateSpan
variable {G : Type} [CommGroup G] (L : G → ℝ) {ι : Type} [Fintype ι] (χ : ι → G →* ℂˣ)
namespace GlobalTheory.TranslateSpan
theorem _root_.solution (hL : ∀ x y, L (x * y) = L x + L y) (h0 : ∃ t, L t ≠ 0)
    (hχ : Function.Injective χ) (i₀ : ι) (n : ℕ) :
    ∀ P : ι → ℂ[X], ∑ i, weight (P i) = n → P i₀ ≠ 0 →
      (fun t => ((χ i₀ t : ℂˣ) : ℂ)) ∈ spanTr L χ P := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro P hn hP
  have step : ∀ (s : G) (i₁ : ι), P i₁ ≠ 0 →
      diff (χ i₀ s : ℂˣ) (χ i₁ s : ℂˣ) (L s) (P i₀) ≠ 0 →
      (fun t => ((χ i₀ t : ℂˣ) : ℂ)) ∈ spanTr L χ P := by
    intro s i₁ h1 h2
    refine spanTr_diff_le L χ hL P s (χ i₁ s : ℂˣ) (ih _ ?_ _ rfl h2)
    rw [← hn]
    exact Finset.sum_lt_sum (fun i _ => weight_diff_le _ _ _ _)
      ⟨i₁, Finset.mem_univ _, weight_diff_lt _ _ _ h1⟩
  by_cases hA : ∃ i₁, i₁ ≠ i₀ ∧ P i₁ ≠ 0
  · obtain ⟨i₁, hi, h1⟩ := hA
    obtain ⟨s, hs⟩ : ∃ s, χ i₀ s ≠ χ i₁ s := by
      by_contra hc
      push Not at hc
      exact hi (hχ (MonoidHom.ext hc)).symm
    exact step s i₁ h1 (diff_ne_zero _ _ _ _ (fun e => hs (Units.ext e)) hP)
  · push Not at hA
    by_cases hd : (P i₀).natDegree = 0
    · obtain ⟨c, hc⟩ : ∃ c, P i₀ = C c := ⟨_, eq_C_of_natDegree_eq_zero hd⟩
      have hc0 : c ≠ 0 := by rintro rfl; exact hP (by simpa using hc)
      have h2 : (fun t : G => ∑ i, (P i).eval ((L (1 * t) : ℝ) : ℂ) *
        ((χ i (1 * t) : ℂˣ) : ℂ)) ∈ spanTr L χ P := Submodule.subset_span ⟨1, rfl⟩
      convert Submodule.smul_mem _ c⁻¹ h2 using 1
      funext t
      simp only [Pi.smul_apply, smul_eq_mul, one_mul]
      rw [Finset.sum_eq_single i₀ (fun i _ hi => by simp [hA i hi]) (by simp), hc, eval_C,
        ← mul_assoc, inv_mul_cancel₀ hc0, one_mul]
    · obtain ⟨s, hs⟩ := h0
      exact step s i₀ hP (diff_self_ne_zero _ _ _ (Units.ne_zero _) (by exact_mod_cast hs) hd)
end GlobalTheory.TranslateSpan
