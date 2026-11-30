-- Prove2me | solution 1 for SumsDifferences.entropy_le_of_gibbs
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T22:28:24.329471+00:00
-- url     : https://prove2.me/submissions/b768d1e0-a917-4760-9de5-81dfc264227c

module
public import Mathlib
public import Definitions.hex_e4.hex_7c.Def_SumDifference_FinEntropy

set_option autoImplicit true
@[expose] public section
public section
open Finset Real
open SumsDifferences
variable {ι α : Type*}
namespace SumsDifferences
theorem _root_.solution {s : Finset ι} {p q : ι → ℝ}
    (hp : ∀ i ∈ s, 0 ≤ p i) (hq0 : ∀ i ∈ s, 0 ≤ q i) (hq : ∀ i ∈ s, 0 < p i → 0 < q i)
    (hsum : ∑ i ∈ s, q i ≤ ∑ i ∈ s, p i) :
    entropy s p ≤ ∑ i ∈ s, -(p i * Real.log (q i)) := by
  have key : ∀ i ∈ s, Real.negMulLog (p i) - -(p i * Real.log (q i)) ≤ q i - p i := by
    intro i hi
    rcases eq_or_lt_of_le (hp i hi) with h | h
    · simp only [Real.negMulLog, ← h]
      simpa using hq0 i hi
    · have hqi := hq i hi h
      have hlog : Real.log (q i / p i) ≤ q i / p i - 1 :=
        Real.log_le_sub_one_of_pos (by positivity)
      rw [Real.log_div (ne_of_gt hqi) (ne_of_gt h)] at hlog
      have hmul : p i * (Real.log (q i) - Real.log (p i)) ≤ p i * (q i / p i - 1) :=
        mul_le_mul_of_nonneg_left hlog h.le
      have h2 : p i * (q i / p i - 1) = q i - p i := by field_simp
      simp only [Real.negMulLog]
      nlinarith
  have hsub := Finset.sum_le_sum key
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib] at hsub
  simp only [entropy]
  linarith
end SumsDifferences
