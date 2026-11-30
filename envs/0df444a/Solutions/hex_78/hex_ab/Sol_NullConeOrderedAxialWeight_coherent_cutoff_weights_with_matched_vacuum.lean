-- Prove2me | solution 1 for NullConeOrderedAxialWeight.coherent_cutoff_weights_with_matched_vacuum
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-30T00:58:39.346744+00:00
-- url     : https://prove2.me/submissions/756c52ce-1a64-45b7-9102-ee466d831c3b

import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Factorial.Basic

open scoped BigOperators

namespace NullConeOrderedAxialWeight

noncomputable section

def indicator (clock : ℕ → ℝ) (n : ℕ) : ℝ :=
  if clock n ≤ 1 then 1 else 0

theorem indicator_ground_only (clock : ℕ → ℝ) (h0 : clock 0 < 1)
    (hrest : ∀ n : ℕ, 0 < n → 1 < clock n) (n : ℕ) :
    indicator clock n = if n = 0 then 1 else 0 := by
  by_cases hn : n = 0
  · simp [indicator, hn, h0.le]
  · simp [indicator, hn, (hrest n (Nat.pos_of_ne_zero hn)).not_ge]

def coherentWeight (clock : ℕ → ℝ) (N : ℕ) (w t : ℝ) : ℝ :=
  w * Real.exp (-t) * (∑ n ∈ Finset.range (N + 1), indicator clock n * t ^ n / (n.factorial : ℝ))

theorem damped_coherent_weight (clock : ℕ → ℝ) (N : ℕ) (w t : ℝ)
    (h0 : clock 0 < 1) (hrest : ∀ n : ℕ, 0 < n → 1 < clock n) :
    coherentWeight clock N w t = w * Real.exp (-t) := by
  have hz : (0 : ℕ) ∈ Finset.range (N + 1) := Finset.mem_range.mpr (Nat.succ_pos N)
  unfold coherentWeight
  rw [Finset.sum_eq_single_of_mem 0 hz]
  · simp [indicator_ground_only clock h0 hrest]
  · intro n _ hn
    simp [indicator_ground_only clock h0 hrest, hn]

/-- Each recalled occupation carries the same integral of its normalized
coherent coefficient when the comparison clock is independent of the pair. -/
theorem free_integrated_weight (N : ℕ) (w : ℝ) :
    (∑ _n ∈ Finset.range (N + 1), w) = ((N : ℝ) + 1) * w := by
  simp [nsmul_eq_mul]

theorem fixed_vacuum_weight (clock : ℕ → ℝ) (N : ℕ) (w : ℝ) (h0 : clock 0 < 1) :
    coherentWeight clock N w 0 = w := by
  have hz : (0 : ℕ) ∈ Finset.range (N + 1) := Finset.mem_range.mpr (Nat.succ_pos N)
  unfold coherentWeight
  rw [Finset.sum_eq_single_of_mem 0 hz]
  · simp [indicator, h0.le]
  · intro n _ hn
    simp [zero_pow (Nat.pos_of_ne_zero hn).ne']


end

end NullConeOrderedAxialWeight

theorem solution
    (clock : ℕ → ℝ) (N : ℕ) (w t : ℝ)
    (h0 : clock 0 < 1) (hrest : ∀ n : ℕ, 0 < n → 1 < clock n) :
    let weight (c : ℕ → ℝ) (x : ℝ) :=
      w * Real.exp (-x) *
        (∑ n ∈ Finset.range (N + 1),
          (if c n ≤ 1 then (1 : ℝ) else 0) * x ^ n / (n.factorial : ℝ))
    let mass (c : ℕ → ℝ) :=
      ∑ n ∈ Finset.range (N + 1), if c n ≤ 1 then w else 0
    weight clock t = w * Real.exp (-t) ∧
      weight (fun _ => clock 0) t =
        w * Real.exp (-t) * (∑ n ∈ Finset.range (N + 1), t ^ n / (n.factorial : ℝ)) ∧
      weight clock 0 = w ∧ weight (fun _ => clock 0) 0 = w ∧
      mass clock = w ∧ mass (fun _ => clock 0) = ((N : ℝ) + 1) * w := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact NullConeOrderedAxialWeight.damped_coherent_weight clock N w t h0 hrest
  · simp [h0.le]
  · exact NullConeOrderedAxialWeight.fixed_vacuum_weight clock N w h0
  · exact NullConeOrderedAxialWeight.fixed_vacuum_weight (fun _ => clock 0) N w h0
  · have hz : (0 : ℕ) ∈ Finset.range (N + 1) :=
      Finset.mem_range.mpr (Nat.succ_pos N)
    rw [Finset.sum_eq_single_of_mem 0 hz]
    · simp [h0.le]
    · intro n _ hn
      simp [(hrest n (Nat.pos_of_ne_zero hn)).not_ge]
  · simpa only [if_pos h0.le] using NullConeOrderedAxialWeight.free_integrated_weight N w
