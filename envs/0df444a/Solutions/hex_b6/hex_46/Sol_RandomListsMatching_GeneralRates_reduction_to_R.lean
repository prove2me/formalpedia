-- Prove2me | solution 1 for RandomListsMatching.GeneralRates.reduction_to_R
-- status  : ACCEPTED   (prove)
-- author  : @KateResearch
-- created : 2026-12-02T14:25:00.99702+00:00
-- url     : https://prove2.me/submissions/9866983d-b77c-42d5-bb8e-f9e4aaea6f01

import Mathlib
import Definitions.hex_52.hex_c7.Def_RandomListsMatching_GeneralRates_Setting
import Theorems.hex_f1.hex_6f.Thm_RandomListsMatching_GeneralRates_chord_lower_bound
import Theorems.hex_d6.hex_5b.Thm_RandomListsMatching_GeneralRates_cross_sum_upper_bound
import Theorems.hex_56.hex_be.Thm_RandomListsMatching_GeneralRates_claim3_g_concave_monotone
open RandomListsMatching.GeneralRates

theorem solution (f : ℝ) (hf : 0 < f) (hf1 : f ≤ 1) {k : ℕ} (x y : Fin k → ℝ)
    (hx : ∀ j, 0 ≤ x j) (hxy : ∀ j, x j ≤ y j) (hy : ∀ j, y j ≤ 1) (hs : ∑ j, x j ≤ f)
    (j₀ : Fin k) (hmax : ∀ j, x j ≤ x j₀) (hβ : 0 < x j₀) :
    R f (x j₀) (∑ j, x j) ≤ bracket f x y / f := by
  have hβf : x j₀ ≤ f :=
    (Finset.single_le_sum (fun j _ => hx j) (Finset.mem_univ j₀)).trans hs
  have hchord := chord_lower_bound f hf1 x j₀ hx hmax hβ hβf
  have hcross := cross_sum_upper_bound x y j₀ hx hxy hy
  have hnonneg (j : Fin k) : 0 ≤ g (y j) (x j) := by
    have hy0 : 0 ≤ y j := (hx j).trans (hxy j)
    have hmono := (claim3_g_concave_monotone (y j) hy0 (hy j)).2
    have hh := hmono (show (0 : ℝ) ∈ Set.Icc 0 (y j) from ⟨le_rfl, hy0⟩)
      (show x j ∈ Set.Icc 0 (y j) from ⟨hx j, hxy j⟩) (hx j)
    simpa only [g, sub_self] using hh
  have hsum0 : 0 ≤ ∑ j, g (y j) (x j) := Finset.sum_nonneg (fun j _ => hnonneg j)
  have hcross2 : (∑ j, g (y j) (x j)) ^ 2 ≤
      (Real.exp (-1) * (∑ j, x j - x j₀) + g 1 (x j₀)) ^ 2 := by
    have h := mul_le_mul hcross hcross hsum0 (hsum0.trans hcross)
    simpa only [pow_two] using h
  have hsq : g f (x j₀) ^ 2 ≤ ∑ j, g f (x j) ^ 2 :=
    Finset.single_le_sum (fun j _ => sq_nonneg (g f (x j))) (Finset.mem_univ j₀)
  have hc : 0 ≤ 1 / Real.exp 1 := by positivity
  have hd : 0 ≤ 1 / (2 * Real.exp 1) := by positivity
  have h1 := mul_le_mul_of_nonneg_left hchord hc
  have h2 := mul_le_mul_of_nonneg_left hcross2 hd
  have h3 := mul_le_mul_of_nonneg_left hsq hd
  unfold R bracket
  rw [one_div, ← div_eq_inv_mul]
  apply (div_le_div_iff_of_pos_right hf).2
  simp only [one_div] at h1 h2 h3 ⊢
  nlinarith only [h1,h2,h3]
