-- Prove2me | solution 1 for WeightedOrderAlignment.optimal_discard_complement
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-11-29T12:27:36.843162+00:00
-- url     : https://prove2.me/submissions/edc73317-22be-47d3-9273-ad71da7d2709

import Definitions.hex_65.hex_5e.Def_WeightedOrderAlignment

open WeightedOrderAlignment

private theorem dualWeight (xs : List (Nat × Nat)) (lo : Nat) :
    minDiscard xs lo + maxRetain xs lo = totalWeight xs := by
  induction xs generalizing lo with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨r,w⟩ := x
    have h0 := ih lo
    have h1 := ih (r+1)
    change minDiscard ((r,w)::xs) lo + maxRetain ((r,w)::xs) lo = w + totalWeight xs
    by_cases h : lo ≤ r <;> simp only [minDiscard, maxRetain, h, ↓reduceIte] <;> omega

private theorem bestExists (xs : List (Nat × Nat)) (lo : Nat) :
    Feasible lo xs (maxRetain xs lo) := by
  induction xs generalizing lo with
  | nil => exact .nil lo
  | cons x xs ih =>
    obtain ⟨r,w⟩ := x
    by_cases h : lo ≤ r
    · simp only [maxRetain, h, ↓reduceIte]
      by_cases hmax : maxRetain xs lo ≤ w + maxRetain xs (r+1)
      · rw [Nat.max_eq_right hmax]; exact .take h (ih _)
      · rw [Nat.max_eq_left (by omega)]; exact .skip (ih _)
    · simpa only [maxRetain, h, ↓reduceIte] using
        (Feasible.skip (r:=r) (w:=w) (ih lo))

private theorem dominates {lo xs v} (h : Feasible lo xs v) : v ≤ maxRetain xs lo := by
  induction h with
  | nil => exact Nat.le_refl 0
  | @skip lo r w xs v _ ih =>
    by_cases hr : lo ≤ r <;> simp only [maxRetain,hr,↓reduceIte] <;> omega
  | @take lo r w xs v hr _ ih =>
    simp only [maxRetain, hr, ↓reduceIte]; omega

theorem solution (xs : List (Nat × Nat)) :
    WeightedOrderAlignment.minimumDiscardedWeight xs + WeightedOrderAlignment.maximumCommonSubsequenceWeight xs =
      WeightedOrderAlignment.totalWeight xs ∧
    WeightedOrderAlignment.Feasible 0 xs (WeightedOrderAlignment.maximumCommonSubsequenceWeight xs) ∧
    ∀ v, WeightedOrderAlignment.Feasible 0 xs v → v ≤ WeightedOrderAlignment.maximumCommonSubsequenceWeight xs :=
  ⟨dualWeight xs 0, bestExists xs 0, fun _ hv => dominates hv⟩
