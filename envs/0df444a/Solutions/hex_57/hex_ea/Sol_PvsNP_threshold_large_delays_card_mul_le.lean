-- Prove2me | solution 1 for PvsNP.threshold_large_delays_card_mul_le
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-11-28T00:48:29.76725+00:00
-- url     : https://prove2.me/submissions/37f6597f-db77-4477-87fe-346039b7ef63

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Order.Monotone.Basic
import Lean.Elab.Tactic.Omega

set_option autoImplicit false

namespace PvsNP

/-- If a scan cutoff decreases with the required distance threshold, the
total extra scan length from lowering each threshold by a fixed shift is
bounded by the shift times the maximum cutoff. -/
theorem threshold_delay_sum_le (cutoff : ℕ → ℕ) (decreasing : Antitone cutoff)
    (maximum first count shift : ℕ) (bounded : ∀ threshold, cutoff threshold ≤ maximum) :
    (∑ i ∈ Finset.range count, (cutoff (first + i) - cutoff (first + i + shift))) ≤
      shift * maximum := by
  let total := fun i => cutoff (first + i)
  have pointwise (i : ℕ) : total (i + shift) ≤ total i := by
    apply decreasing
    omega
  have balance :
      (∑ i ∈ Finset.range count, (total i - total (i + shift))) +
        (∑ i ∈ Finset.range count, total (i + shift)) =
          ∑ i ∈ Finset.range count, total i := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    exact Nat.sub_add_cancel (pointwise i)
  have splitCount := Finset.sum_range_add total count shift
  have splitShift := Finset.sum_range_add total shift count
  rw [Nat.add_comm count shift] at splitCount
  have shiftedSum :
      (∑ i ∈ Finset.range count, total (shift + i)) =
        ∑ i ∈ Finset.range count, total (i + shift) := by
    apply Finset.sum_congr rfl
    intro i _
    rw [Nat.add_comm shift i]
  rw [shiftedSum] at splitShift
  have initialBound : (∑ i ∈ Finset.range shift, total i) ≤ shift * maximum := by
    calc
      (∑ i ∈ Finset.range shift, total i) ≤ ∑ _i ∈ Finset.range shift, maximum :=
        Finset.sum_le_sum fun i _ => bounded (first + i)
      _ = shift * maximum := by simp
  have result :
      (∑ i ∈ Finset.range count, (total i - total (i + shift))) ≤ shift * maximum := by
    omega
  simpa only [total, Nat.add_assoc] using result

end PvsNP

/-- There can be few thresholds with a large delay from the same robustness
shift, without making any regularity assumption on the profile. -/
theorem solution (cutoff : ℕ → ℕ) (decreasing : Antitone cutoff)
    (maximum first count shift large : ℕ) (bounded : ∀ threshold, cutoff threshold ≤ maximum) :
    let bad := (Finset.range count).filter fun i =>
      large ≤ cutoff (first + i) - cutoff (first + i + shift)
    bad.card * large ≤ shift * maximum := by
  dsimp
  let delay := fun i => cutoff (first + i) - cutoff (first + i + shift)
  let bad := (Finset.range count).filter fun i => large ≤ delay i
  change bad.card * large ≤ shift * maximum
  calc
    bad.card * large = ∑ _i ∈ bad, large := by simp
    _ ≤ ∑ i ∈ bad, delay i :=
      Finset.sum_le_sum fun _ hi => (Finset.mem_filter.mp hi).2
    _ ≤ ∑ i ∈ Finset.range count, delay i :=
      Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    _ ≤ shift * maximum := PvsNP.threshold_delay_sum_le cutoff decreasing maximum first count shift bounded
