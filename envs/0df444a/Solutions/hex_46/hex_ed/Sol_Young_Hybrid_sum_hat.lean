-- Prove2me | solution 1 for Young.Hybrid.sum_hat
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:20:22.729977+00:00
-- url     : https://prove2.me/submissions/ef26f72a-ac5a-445f-9571-eccf5d1dbc0e

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_ea.hex_5b.Def_Young_Hybrid_BilBlocks
import Definitions.hex_dd.hex_26.Def_Young_Hybrid_BilCalc
import Mathlib

set_option maxHeartbeats 10000000

/-!
# Localizing a bilinear bound to `t`-blocks (Theorem 1.5, stage E2)

If `K(j₁, t₁, j₂, t₂) = 0` for `|t₁ - t₂| > 2T'`, then a bilinear bound for coefficients supported
on blocks `[(m-1)T', (m+1)T']` with `|m₁ - m₂| ≤ 4` gives one for all coefficients, with a factor 9
(`bilBound_of_blocks`). The blocks come from the hat functions `hat T' m`, which form a partition of
unity.
-/

open Finset MeasureTheory
open scoped ComplexConjugate

namespace Young.Hybrid

















variable {ι ι₁ ι₂ : Type*}



variable {J₁ : Finset ι₁} {J₂ : Finset ι₂}



















end Young.Hybrid



set_option maxHeartbeats 10000000
open Finset MeasureTheory
open scoped ComplexConjugate
open Young
open Young.Hybrid

/-- The hats at `⌊t/T'⌋` and `⌊t/T'⌋ + 1` add up to `1`; all others vanish. -/
theorem solution {T' : ℝ} (hT : 0 < T') (t : ℝ) {A : Finset ℤ} (hA : ⌊t / T'⌋ ∈ A)
    (hA' : ⌊t / T'⌋ + 1 ∈ A) : ∑ m ∈ A, hat T' m t = 1 := by
  set n := ⌊t / T'⌋
  have hn : (n : ℝ) ≤ t / T' := Int.floor_le _
  have hn' : t / T' < n + 1 := Int.lt_floor_add_one _
  have hz : ∀ m ∈ A, m ≠ n → m ≠ n + 1 → hat T' m t = 0 := by
    intro m _ h1 h2
    unfold hat
    refine max_eq_left ?_
    have : 1 ≤ |t / T' - m| := by
      rcases lt_or_gt_of_ne h1 with h | h
      · have : (m : ℝ) ≤ n - 1 := by exact_mod_cast (Int.le_sub_one_iff.2 h)
        rw [abs_of_pos (by linarith)]; linarith
      · have h' : n + 1 < m := lt_of_le_of_ne (Int.add_one_le_iff.2 h) (Ne.symm h2)
        have : (n : ℝ) + 2 ≤ m := by exact_mod_cast (show n + 2 ≤ m by omega)
        rw [abs_of_neg (by linarith)]; linarith
    linarith
  have hne : n ≠ n + 1 := by omega
  rw [← sum_subset (show {n, n + 1} ⊆ A from by
      intro x hx; rcases mem_insert.1 hx with rfl | hx
      · exact hA
      · rw [mem_singleton.1 hx]; exact hA')
    (fun m hm hm' ↦ by
      simp only [mem_insert, mem_singleton, not_or] at hm'
      exact hz m hm hm'.1 hm'.2),
    sum_pair hne]
  unfold hat
  push_cast
  rw [max_eq_right (by rw [abs_of_nonneg (by linarith)]; linarith),
    max_eq_right (by rw [abs_of_neg (by linarith)]; linarith),
    abs_of_nonneg (by linarith), abs_of_neg (by linarith)]
  ring
