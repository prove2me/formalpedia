-- Prove2me | solution 1 for Kyprianou.Ch05.shiftedClosedHitLimitTransferV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T10:31:37.594968+00:00
-- url     : https://prove2.me/submissions/7dbbbf8e-c232-454e-8457-e34dedf19eb8

import Mathlib.Data.ENNReal.Operations
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.Instances.NNReal.Lemmas
open Set
open scoped NNReal ENNReal
set_option autoImplicit false

/-- Translating both sides of a delayed closed-hit approximation by the same
finite time transfers it to the relative clock. -/
theorem solution (f : ℝ≥0 → ℝ) (s a : ℝ≥0) (x : ℝ)
    (hadd : ∀ U : Set ℝ,
      sInf ((fun t : ℝ≥0 => (t : ℝ≥0∞)) '' {t | s + a ≤ t ∧ f t ∈ U}) =
        (s : ℝ≥0∞) +
        sInf ((fun u : ℝ≥0 => (u : ℝ≥0∞)) '' {u | a ≤ u ∧ f (s + u) ∈ U}))
    (hlim : (⨆ n : ℕ, sInf ((fun t : ℝ≥0 => (t : ℝ≥0∞)) ''
      {t | s + a ≤ t ∧ f t ∈ Metric.thickening (1 / ((n : ℝ) + 1)) {x}})) =
        sInf ((fun t : ℝ≥0 => (t : ℝ≥0∞)) '' {t | s + a ≤ t ∧ f t = x})) :
    (⨆ n : ℕ, sInf ((fun u : ℝ≥0 => (u : ℝ≥0∞)) ''
      {u | a ≤ u ∧ f (s + u) ∈ Metric.thickening (1 / ((n : ℝ) + 1)) {x}})) =
      sInf ((fun u : ℝ≥0 => (u : ℝ≥0∞)) '' {u | a ≤ u ∧ f (s + u) = x}) := by
  have hc := hadd {x}
  simp only [mem_singleton_iff] at hc
  simp only [hadd, hc] at hlim
  rw [← ENNReal.add_iSup] at hlim
  exact (ENNReal.add_right_inj ENNReal.coe_ne_top).mp hlim
