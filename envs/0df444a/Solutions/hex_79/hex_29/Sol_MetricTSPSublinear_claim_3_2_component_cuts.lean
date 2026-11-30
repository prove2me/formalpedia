-- Prove2me | solution 1 for MetricTSPSublinear.claim_3_2_component_cuts
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T17:42:01.489161+00:00
-- url     : https://prove2.me/submissions/b6671804-0554-4be9-8afa-07cc3696b832

import Mathlib

open Finset

theorem solution {V ι : Type} [Fintype V] [DecidableEq ι] (b : V → ι) (J : Finset ι)
    (hJ : ∀ v, b v ∈ J) (x : V → V → ℝ)
    (hcut : ∀ j ∈ J, 1 ≤ ∑ u, ∑ v, (if b u = j ∧ b v ≠ j then x u v else 0)) :
    (J.card : ℝ) / 2 ≤ (1 / 2) * ∑ u, ∑ v, (if b u ≠ b v then x u v else 0) := by
  classical
  have hsum : ∑ j ∈ J, ∑ u, ∑ v, (if b u = j ∧ b v ≠ j then x u v else 0)
      = ∑ u, ∑ v, (if b u ≠ b v then x u v else 0) := by
    rw [sum_comm]
    apply sum_congr rfl; intro u _
    rw [sum_comm]
    apply sum_congr rfl; intro v _
    rw [sum_eq_single_of_mem (b u) (hJ u)]
    · by_cases h : b u = b v
      · simp [h]
      · simp [h, Ne.symm h]
    · intro j _ hj
      have : ¬ b u = j := fun h => hj h.symm
      simp [this]
  have hJle : (J.card : ℝ) ≤ ∑ j ∈ J, ∑ u, ∑ v, (if b u = j ∧ b v ≠ j then x u v else 0) := by
    calc (J.card : ℝ) = ∑ j ∈ J, (1 : ℝ) := by simp
      _ ≤ _ := sum_le_sum hcut
  rw [hsum] at hJle
  linarith
