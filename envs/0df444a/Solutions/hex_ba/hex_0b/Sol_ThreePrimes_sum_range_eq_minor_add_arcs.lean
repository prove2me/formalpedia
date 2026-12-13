-- Prove2me | solution 1 for ThreePrimes.sum_range_eq_minor_add_arcs
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T17:27:16.358858+00:00
-- url     : https://prove2.me/submissions/dea93f56-0fd9-4bfe-aa97-543c92d667df

import Mathlib
import Definitions.hex_b5.hex_f0.Def_TP_ThreePrimes_Arcs
import Theorems.hex_8e.hex_a4.Thm_ThreePrimes_arcs_disjoint

open Finset ArithmeticFunction ElliottHalberstam
open scoped Classical
open ThreePrimes
theorem solution {M N L P : ℕ} (hP : 1 ≤ P) (hLP : 2 * L * P ^ 2 < N)
    (g : ℕ → ℂ) :
    ∑ j ∈ range M, g j = ∑ j ∈ minor M N L P, g j + ∑ x ∈ arcIdx P, ∑ j ∈ arc M N L x, g j := by
  rw [← sum_filter_not_add_sum_filter (range M) (fun j ↦ ∃ x ∈ arcIdx P, j ∈ arc M N L x)]
  congr 1
  · refine sum_congr ?_ fun _ _ ↦ rfl
    ext j; simp only [minor, mem_filter, not_exists, not_and]
  · rw [← sum_biUnion (arcs_disjoint hP hLP)]
    refine sum_congr ?_ fun _ _ ↦ rfl
    ext j
    simp only [mem_filter, mem_range, mem_biUnion]
    constructor
    · rintro ⟨_, h⟩; exact h
    · rintro ⟨x, hx, hj⟩
      exact ⟨(mem_range.1 (mem_filter.1 hj).1), x, hx, hj⟩
