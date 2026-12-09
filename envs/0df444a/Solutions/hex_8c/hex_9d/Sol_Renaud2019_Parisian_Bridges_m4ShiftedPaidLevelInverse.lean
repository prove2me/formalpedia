-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.m4ShiftedPaidLevelInverse
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-09T03:14:33.536508+00:00
-- url     : https://prove2.me/submissions/db3fd61e-96c1-4e88-b9f3-bda6ea49396a

import Mathlib.Data.ENNReal.Operations
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Tactic

open Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false

/-- If no level y≥0 is paid before recovery, absolute payout clocks are
exactly the recovery time plus their clocks relative to recovery. -/

theorem solution (A : ℝ≥0 → ℝ) (s : ℝ≥0) (y : ℝ)
    (hBefore : ∀ t < s, A t ≤ y) :
    (⨅ (t : ℝ≥0) (_ : y < A t), (t:ℝ≥0∞)) =
      (s:ℝ≥0∞)+(⨅ (u : ℝ≥0) (_ : y < A (s+u)), (u:ℝ≥0∞)) := by
  apply le_antisymm
  · rw [ENNReal.add_iInf]
    refine le_iInf fun u => ?_
    rw [ENNReal.add_iInf]
    refine le_iInf fun hu => ?_
    exact (iInf₂_le (f := fun (t : ℝ≥0) (_ : y < A t) => (t:ℝ≥0∞)) (s + u) hu).trans (by rw [ENNReal.coe_add])
  · refine le_iInf₂ fun t ht => ?_
    have hs : s ≤ t := by
      by_contra h
      push_neg at h
      linarith [hBefore t h]
    have hle : (⨅ (u : ℝ≥0) (_ : y < A (s+u)), (u:ℝ≥0∞)) ≤ ((t - s : ℝ≥0) : ℝ≥0∞) :=
      iInf₂_le (f := fun (u : ℝ≥0) (_ : y < A (s+u)) => (u:ℝ≥0∞)) (t - s)
        (by rwa [add_tsub_cancel_of_le hs])
    calc (s:ℝ≥0∞) + (⨅ (u : ℝ≥0) (_ : y < A (s+u)), (u:ℝ≥0∞))
        ≤ (s:ℝ≥0∞) + ((t - s : ℝ≥0) : ℝ≥0∞) := by gcongr
      _ = t := by rw [← ENNReal.coe_add, add_tsub_cancel_of_le hs]
#print axioms solution
