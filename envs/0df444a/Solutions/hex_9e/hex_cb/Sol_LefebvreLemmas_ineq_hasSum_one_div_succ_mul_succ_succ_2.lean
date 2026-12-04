-- Prove2me | solution 2 for LefebvreLemmas.ineq_hasSum_one_div_succ_mul_succ_succ
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-04T08:49:49.147257+00:00
-- url     : https://prove2.me/submissions/152aaad6-713a-4233-a0d1-7468e2409606

import Mathlib

set_option autoImplicit false

open Filter Topology

theorem solution : HasSum (fun n : ℕ => 1 / (((n : ℝ) + 1) * ((n : ℝ) + 2))) 1 := by
  have hpart : ∀ n : ℕ, ∑ k ∈ Finset.range n, 1 / (((k : ℝ) + 1) * ((k : ℝ) + 2)) =
      1 - 1 / ((n : ℝ) + 1) := by
    intro n
    induction n with
    | zero => norm_num
    | succ m ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      field_simp
      ring
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun n => by positivity)]
  simp_rw [hpart]
  have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_sub 1
  simpa using h
