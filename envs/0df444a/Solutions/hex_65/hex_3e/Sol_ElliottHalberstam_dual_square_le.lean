-- Prove2me | solution 1 for ElliottHalberstam.dual_square_le
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:18:46.17019+00:00
-- url     : https://prove2.me/submissions/916b51b8-5668-46d9-afee-a2091839c0e6

import Mathlib
import Definitions.hex_20.hex_86.Def_EH_LargeSieve
import Theorems.hex_07.hex_ef.Thm_ElliottHalberstam_norm_dirichlet_mul_le
import Theorems.hex_db.hex_09.Thm_ElliottHalberstam_sum_spaced_le
import Theorems.hex_6d.hex_9a.Thm_ElliottHalberstam_sum_sum_normSq_eq

section
open Finset

namespace ElliottHalberstam

theorem eC_zero : eC 0 = 1 := by simp [eC]

theorem norm_eC (x : ℝ) : ‖eC x‖ = 1 := Complex.norm_exp_ofReal_mul_I _

theorem eC_neg (x : ℝ) : eC (-x) = (starRingEnd ℂ) (eC x) := by
  rw [eC, eC, ← Complex.exp_conj]; congr 1
  rw [map_mul, Complex.conj_ofReal, Complex.conj_I]; push_cast; ring

theorem norm_dirichlet_sq_le (K : ℕ) {β : ℝ} (hβ : 0 < distInt β) :
    ‖∑ k ∈ range K, eC (k * β)‖ ^ 2 ≤ 1 / (4 * distInt β ^ 2) := by
  have h := norm_dirichlet_mul_le K β
  have h0 := norm_nonneg (∑ k ∈ range K, eC (k * β))
  rw [le_div_iff₀ (by positivity)]
  nlinarith [mul_nonneg h0 hβ.le]

theorem dirichlet_neg (K : ℕ) (β : ℝ) :
    ‖∑ k ∈ range K, eC (k * (-β))‖ = ‖∑ k ∈ range K, eC (k * β)‖ := by
  have : ∑ k ∈ range K, eC (k * (-β)) = (starRingEnd ℂ) (∑ k ∈ range K, eC (k * β)) := by
    rw [map_sum]; exact sum_congr rfl fun k _ ↦ by rw [mul_neg, eC_neg]
  rw [this, RCLike.norm_conj]

variable {ι : Type*}

variable [DecidableEq ι]

end ElliottHalberstam
end

open Finset
open ElliottHalberstam
variable {ι : Type*}
variable [DecidableEq ι]
theorem solution (α : ι → ℝ) (s : Finset ι) {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ r ∈ s, ∀ r' ∈ s, r ≠ r' → δ ≤ distInt (α r - α r')) (b : ι → ℂ) (c : ℝ)
    (K : ℕ) :
    ∑ k ∈ range K, ∑ l ∈ range K, ‖∑ r ∈ s, b r * eC ((c + k + l) * α r)‖ ^ 2 ≤
      ((K : ℝ) ^ 2 + 1 / δ ^ 2) * ∑ r ∈ s, ‖b r‖ ^ 2 := by
  set G : ι → ι → ℝ := fun r r' ↦ ‖∑ k ∈ range K, eC (k * (α r - α r'))‖ ^ 2 with hG
  have hG0 : ∀ r r', 0 ≤ G r r' := fun r r' ↦ by positivity
  have hGsymm : ∀ r r', G r r' = G r' r := fun r r' ↦ by
    simp only [hG]
    rw [← dirichlet_neg K (α r' - α r)]
    congr 3
    ext k; congr 1; ring
  have hGdiag : ∀ r, G r r = (K : ℝ) ^ 2 := fun r ↦ by
    simp [hG, eC_zero]
  have hGsum : ∀ r ∈ s, ∑ r' ∈ s, G r r' ≤ (K : ℝ) ^ 2 + 1 / δ ^ 2 := by
    intro r hr
    rw [← add_sum_erase s _ hr, hGdiag]
    refine add_le_add le_rfl (le_trans (sum_le_sum fun r' hr' ↦ ?_) (sum_spaced_le α s hδ hsep r hr))
    rw [hGsymm]
    have hd : δ ≤ distInt (α r' - α r) :=
      hsep r' (mem_of_mem_erase hr') r hr (ne_of_mem_erase hr')
    exact norm_dirichlet_sq_le K (lt_of_lt_of_le hδ hd)
  set L : ℝ := ∑ k ∈ range K, ∑ l ∈ range K, ‖∑ r ∈ s, b r * eC ((c + k + l) * α r)‖ ^ 2
    with hL
  have hL0 : 0 ≤ L := sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ by positivity
  have h1 : L ≤ ∑ r ∈ s, ∑ r' ∈ s, ‖b r‖ * ‖b r'‖ * G r r' := by
    have hLn : L = ‖(L : ℂ)‖ := by rw [Complex.norm_real, Real.norm_of_nonneg hL0]
    rw [hLn, hL, sum_sum_normSq_eq]
    refine (norm_sum_le _ _).trans (sum_le_sum fun r _ ↦ (norm_sum_le _ _).trans
      (sum_le_sum fun r' _ ↦ ?_))
    rw [norm_mul, norm_mul, norm_mul, RCLike.norm_conj, norm_eC, norm_pow, one_mul]
  have h2 : ∑ r ∈ s, ∑ r' ∈ s, ‖b r‖ * ‖b r'‖ * G r r' ≤
      ∑ r ∈ s, ∑ r' ∈ s, (‖b r‖ ^ 2 / 2 * G r r' + ‖b r'‖ ^ 2 / 2 * G r r') := by
    refine sum_le_sum fun r _ ↦ sum_le_sum fun r' _ ↦ ?_
    have := hG0 r r'
    nlinarith [sq_nonneg (‖b r‖ - ‖b r'‖)]
  have h3 : ∑ r ∈ s, ∑ r' ∈ s, (‖b r‖ ^ 2 / 2 * G r r' + ‖b r'‖ ^ 2 / 2 * G r r') =
      ∑ r ∈ s, ‖b r‖ ^ 2 * ∑ r' ∈ s, G r r' := by
    simp_rw [sum_add_distrib]
    have e : ∑ r ∈ s, ∑ r' ∈ s, ‖b r'‖ ^ 2 / 2 * G r r' =
        ∑ r ∈ s, ∑ r' ∈ s, ‖b r‖ ^ 2 / 2 * G r r' := by
      rw [sum_comm]
      exact sum_congr rfl fun r _ ↦ sum_congr rfl fun r' _ ↦ by rw [hGsymm]
    rw [e, ← sum_add_distrib]
    refine sum_congr rfl fun r _ ↦ ?_
    rw [← sum_add_distrib, mul_sum]
    exact sum_congr rfl fun r' _ ↦ by ring
  calc L ≤ ∑ r ∈ s, ‖b r‖ ^ 2 * ∑ r' ∈ s, G r r' := h1.trans (h2.trans h3.le)
    _ ≤ ∑ r ∈ s, ‖b r‖ ^ 2 * ((K : ℝ) ^ 2 + 1 / δ ^ 2) :=
        sum_le_sum fun r hr ↦ mul_le_mul_of_nonneg_left (hGsum r hr) (by positivity)
    _ = ((K : ℝ) ^ 2 + 1 / δ ^ 2) * ∑ r ∈ s, ‖b r‖ ^ 2 := by rw [← sum_mul, mul_comm]
