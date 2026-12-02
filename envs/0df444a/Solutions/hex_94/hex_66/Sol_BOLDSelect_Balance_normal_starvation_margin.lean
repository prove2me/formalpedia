-- Prove2me | solution 1 for BOLDSelect.Balance.normal_starvation_margin
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T09:08:52.249212+00:00
-- url     : https://prove2.me/submissions/79fea42d-3eee-4326-8698-5234614c828d

import Mathlib

open scoped NNReal

namespace BOLDSelect.Balance

end BOLDSelect.Balance

open BOLDSelect.Balance

theorem solution {M : ℕ} (s : Fin M → ℝ≥0) (hs : ∀ x, s x ≠ 0)
    (μ : Fin M → ℝ) (xstar : Fin M) (hμ : ∀ x, x ≠ xstar → μ x ≠ μ xstar)
    (α : Fin M → ℝ) (hα : ∀ x, 0 < α x)
    (h7 : α xstar ^ 2 / s xstar = ∑ x ∈ Finset.univ.erase xstar, α x ^ 2 / s x)
    (h8 : ∀ x y, x ≠ xstar → y ≠ xstar →
      (μ x - μ xstar) ^ 2 / ((s xstar : ℝ) / α xstar + (s x : ℝ) / α x) =
      (μ y - μ xstar) ^ 2 / ((s xstar : ℝ) / α xstar + (s y : ℝ) / α y))
    (z : Fin M) (hz : z ≠ xstar) :
    (s xstar : ℝ) ^ 2 / α xstar ^ 3 *
      ∑ y ∈ (Finset.univ.erase xstar).erase z,
        α y ^ 3 / (s y : ℝ) ^ 2 * max ((μ y - μ xstar) ^ 2 / (μ z - μ xstar) ^ 2 - 1) 0 < 1 := by
  have hsp : ∀ x, (0 : ℝ) < s x := fun x =>
    lt_of_le_of_ne (s x).2 (fun h => hs x (by exact_mod_cast h.symm))
  set a : ℝ := (s xstar : ℝ) with ha
  set A : ℝ := a / α xstar + (s z : ℝ) / α z with hA
  have ha0 : 0 < a := hsp xstar
  have hα0 := hα xstar
  have hA0 : a / α xstar < A := by
    rw [hA]; have := div_pos (hsp z) (hα z); linarith
  have hApos : 0 < A := lt_trans (div_pos ha0 hα0) hA0
  have hdz : (μ z - μ xstar) ^ 2 > 0 := by
    have := sub_ne_zero.2 (hμ z hz); positivity
  -- each term is at most `α_y² / (s_y A)`
  have hterm : ∀ y ∈ (Finset.univ.erase xstar).erase z,
      α y ^ 3 / (s y : ℝ) ^ 2 * max ((μ y - μ xstar) ^ 2 / (μ z - μ xstar) ^ 2 - 1) 0 ≤
        α y ^ 2 / s y / A := by
    intro y hy
    have hyz : y ≠ z := Finset.ne_of_mem_erase hy
    have hyx : y ≠ xstar := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hy)
    have hsy := hsp y
    have hαy := hα y
    have hByA : 0 < a / α xstar + (s y : ℝ) / α y := by positivity
    have e := h8 y z hyx hz
    rw [← hA] at e
    -- ratio minus one
    have hratio : (μ y - μ xstar) ^ 2 / (μ z - μ xstar) ^ 2 - 1 =
        ((s y : ℝ) / α y - (s z : ℝ) / α z) / A := by
      have e2 : (μ y - μ xstar) ^ 2 = (μ z - μ xstar) ^ 2 / A * (a / α xstar + (s y : ℝ) / α y) := by
        field_simp at e ⊢; linarith
      have hDz : (μ z - μ xstar) ^ 2 ≠ 0 := hdz.ne'
      have hd1 : μ z - μ xstar ≠ 0 := sub_ne_zero.2 (hμ z hz)
      have hAne : A ≠ 0 := hApos.ne'
      calc (μ y - μ xstar) ^ 2 / (μ z - μ xstar) ^ 2 - 1
          = (a / α xstar + (s y : ℝ) / α y) / A - 1 := by
            rw [e2]; congr 1
            rw [div_mul_eq_mul_div, div_div, mul_comm A, ← div_div, mul_div_assoc,
              mul_div_cancel₀ _ hDz]
        _ = ((a / α xstar + (s y : ℝ) / α y) - A) / A := by field_simp
        _ = ((s y : ℝ) / α y - (s z : ℝ) / α z) / A := by rw [hA]; ring_nf
    rw [hratio]
    have hmax : max (((s y : ℝ) / α y - (s z : ℝ) / α z) / A) 0 ≤ ((s y : ℝ) / α y) / A := by
      apply max_le
      · apply div_le_div_of_nonneg_right _ hApos.le
        have := div_pos (hsp z) (hα z); linarith
      · positivity
    calc α y ^ 3 / (s y : ℝ) ^ 2 * max (((s y : ℝ) / α y - (s z : ℝ) / α z) / A) 0
        ≤ α y ^ 3 / (s y : ℝ) ^ 2 * (((s y : ℝ) / α y) / A) :=
          mul_le_mul_of_nonneg_left hmax (by positivity)
      _ = α y ^ 2 / s y / A := by field_simp
  have hsum_le := Finset.sum_le_sum hterm
  rw [← Finset.sum_div] at hsum_le
  -- the sum over `y ≠ x*, z` of `α_y²/s_y`
  have hsplit : ∑ y ∈ (Finset.univ.erase xstar).erase z, α y ^ 2 / (s y : ℝ) =
      α xstar ^ 2 / a - α z ^ 2 / s z := by
    have hzmem : z ∈ Finset.univ.erase xstar := Finset.mem_erase.2 ⟨hz, Finset.mem_univ _⟩
    have := Finset.sum_erase_add _ (fun y => α y ^ 2 / (s y : ℝ)) hzmem
    rw [ha, h7]; linarith
  rw [hsplit] at hsum_le
  have hX0 : 0 ≤ α xstar ^ 2 / a - α z ^ 2 / s z := by
    rw [← hsplit]; exact Finset.sum_nonneg (fun y _ => by have := hsp y; positivity)
  have hXlt : α xstar ^ 2 / a - α z ^ 2 / s z < α xstar ^ 2 / a := by
    have := div_pos (pow_pos (hα z) 2) (hsp z); linarith
  have hfin : (α xstar ^ 2 / a - α z ^ 2 / s z) / A < α xstar ^ 3 / a ^ 2 := by
    calc (α xstar ^ 2 / a - α z ^ 2 / s z) / A ≤ (α xstar ^ 2 / a - α z ^ 2 / s z) / (a / α xstar) :=
          div_le_div_of_nonneg_left hX0 (div_pos ha0 hα0) hA0.le
      _ < (α xstar ^ 2 / a) / (a / α xstar) :=
          div_lt_div_of_pos_right hXlt (div_pos ha0 hα0)
      _ = α xstar ^ 3 / a ^ 2 := by field_simp
  have hc : 0 < a ^ 2 / α xstar ^ 3 := by positivity
  calc a ^ 2 / α xstar ^ 3 * ∑ y ∈ (Finset.univ.erase xstar).erase z,
        α y ^ 3 / (s y : ℝ) ^ 2 * max ((μ y - μ xstar) ^ 2 / (μ z - μ xstar) ^ 2 - 1) 0
      ≤ a ^ 2 / α xstar ^ 3 * ((α xstar ^ 2 / a - α z ^ 2 / s z) / A) :=
        mul_le_mul_of_nonneg_left hsum_le hc.le
    _ < a ^ 2 / α xstar ^ 3 * (α xstar ^ 3 / a ^ 2) := mul_lt_mul_of_pos_left hfin hc
    _ = 1 := by field_simp


