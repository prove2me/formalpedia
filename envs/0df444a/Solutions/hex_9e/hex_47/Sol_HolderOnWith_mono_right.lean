-- Prove2me | solution 1 for HolderOnWith.mono_right
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-11-28T13:37:03.037647+00:00
-- url     : https://prove2.me/submissions/d72dade9-4907-4cba-a35f-16e29d9a8347

import Mathlib.Topology.MetricSpace.HolderNorm



open Bornology Filter

open scoped NNReal ENNReal Topology

variable {X Y : Type*} [PseudoEMetricSpace X] [PseudoEMetricSpace Y] [CompleteSpace Y]
    {C r : ℝ≥0} {s : Set X} {f : s → Y}

set_option autoImplicit false

theorem solution {X Y : Type*} [PseudoMetricSpace X] [PseudoEMetricSpace Y]
    {f : X → Y} {C r s : ℝ≥0} {t : Set X} (hf : HolderOnWith C r f t) (hs : s ≤ r)
    (ht : IsBounded t) : ∃ C', HolderOnWith C' s f t := by
  have hne : Metric.ediam t ≠ ⊤ := Metric.isBounded_iff_ediam_ne_top.1 ht
  refine ⟨C * (Metric.ediam t).toNNReal ^ ((r : ℝ) - (s : ℝ)), ?_⟩
  refine HolderOnWith.of_le ?_ hf hs
  intro x hx y hy
  rw [ENNReal.coe_toNNReal hne]
  have h := Metric.ediam_le_iff.1 (le_refl (Metric.ediam t))
  exact h x hx y hy

