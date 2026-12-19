-- Prove2me | solution 1 for ChoresWMMS.truncated_cost_props
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T15:50:03.198589+00:00
-- url     : https://prove2.me/submissions/0635248a-fae4-4b9d-aa51-02b57f9d52e7

import Mathlib

open Finset

theorem solution {M : Type} (v : M → ℝ) (hv : ∀ e, 0 ≤ v e) (S T : Finset M) (u u' : ℝ)
    (hu : 0 ≤ u) (huu : u ≤ u') [DecidableEq M] (hST : Disjoint S T) :
    ∑ e ∈ S, v e ≤ ∑ e ∈ S, max (v e) u ∧
    (S.card : ℝ) * u ≤ ∑ e ∈ S, max (v e) u ∧
    ∑ e ∈ S, max (v e) u ≤ ∑ e ∈ S, v e + (S.card : ℝ) * u ∧
    ∑ e ∈ S, max (v e) u ≤ ∑ e ∈ S, max (v e) u' ∧
    ∑ e ∈ S ∪ T, max (v e) u = ∑ e ∈ S, max (v e) u + ∑ e ∈ T, max (v e) u := by
  refine ⟨sum_le_sum fun e _ => le_max_left _ _, ?_, ?_, ?_, sum_union hST⟩
  · have : ∑ _e ∈ S, u ≤ ∑ e ∈ S, max (v e) u := sum_le_sum fun e _ => le_max_right _ _
    simpa [sum_const, nsmul_eq_mul] using this
  · have : ∑ e ∈ S, max (v e) u ≤ ∑ e ∈ S, (v e + u) :=
      sum_le_sum fun e _ => max_le (by linarith) (by linarith [hv e])
    rw [sum_add_distrib, sum_const, nsmul_eq_mul] at this
    exact this
  · exact sum_le_sum fun e _ => max_le_max (le_refl _) huu
