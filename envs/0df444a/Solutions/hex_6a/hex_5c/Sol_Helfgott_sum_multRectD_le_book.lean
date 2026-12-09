-- Prove2me | solution 1 for Helfgott.sum_multRectD_le_book
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-09T09:26:38.585187+00:00
-- url     : https://prove2.me/submissions/dc9e3999-5b19-4ef9-8d57-6ca19416fafa

import Mathlib
import Definitions.hex_7b.hex_bf.Def_Helfgott_Datum
import Definitions.hex_5a.hex_59.Def_Helfgott_ZeroRect
import Theorems.hex_da.hex_be.Thm_Helfgott_divB_eq_of_mem_book
import Theorems.hex_46.hex_9d.Thm_Helfgott_sum_divB_le_finsum_book
import Theorems.hex_de.hex_8b.Thm_Helfgott_PolyDatum_zero_count_book
open Complex Metric

open Helfgott in
theorem solution {f : ℂ → ℂ} {B : ℝ → ℝ} {κ : ℝ} (hp : PolyDatum f B κ) {T : ℝ}
    (S : Finset ℂ) (hS : S ⊆ zerosRectD f T)
    (c : ℝ) {r : ℝ} (hr : 0 < r) (hr10 : r < 10) (hball : ∀ u ∈ S, ‖u - (2 + c * I)‖ ≤ r) :
    ∑ u ∈ S, (multRectD f T u : ℝ) ≤ Real.log (B c / 0.355) / Real.log (10 / r) := by
  have h1 := Helfgott.sum_divB_le_finsum_book hp.diff (c := 2) (R := RT T) (c' := 2 + c * I) (r' := r) S
    fun u hu => by
      have hu' := hS hu
      rw [zerosRectD, Finset.mem_filter] at hu'
      have hz := hu'.1
      simp only [zerosIn, Finset.mem_filter, Set.Finite.mem_toFinset, Function.mem_support] at hz
      have hu2 : ‖u - 2‖ < RT T / 2 := hz.2
      refine ⟨?_, ?_⟩
      · rw [Metric.mem_closedBall, dist_eq_norm]
        have : 0 ≤ RT T / 2 := le_trans (norm_nonneg _) hu2.le
        linarith
      · rw [Metric.mem_closedBall, dist_eq_norm, abs_of_pos hr]; exact hball u hu
  have h2 := Helfgott.PolyDatum_zero_count_book hp c hr hr10
  unfold multRectD divB
  push_cast at h1 ⊢
  linarith
