-- Prove2me | solution 1 for HolderOnWith.holderOnWith_of_le_of_le
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T18:18:12.124588+00:00
-- url     : https://prove2.me/submissions/33b6939f-36fc-4e2f-bc5e-1bb120ae1ce9

import Theorems.hex_c9.hex_3c.Thm_HolderWith_HolderWith_of_le_of_le
import Mathlib.Topology.MetricSpace.HolderNorm



open Bornology Filter

open scoped NNReal ENNReal Topology

variable {X Y : Type*} [PseudoEMetricSpace X] [PseudoEMetricSpace Y] [CompleteSpace Y]
    {C r : ℝ≥0} {s : Set X} {f : s → Y}

theorem solution {X Y : Type*} [PseudoEMetricSpace X]
    [PseudoEMetricSpace Y] {f : X → Y} {C₁ C₂ r s t : ℝ≥0} {u : Set X}
    (hf₁ : HolderOnWith C₁ r f u) (hf₂ : HolderOnWith C₂ t f u)
    (hrs : r ≤ s) (hst : s ≤ t) : HolderOnWith (max C₁ C₂) s f u := by
  simp_rw [← HolderWith.restrict_iff] at *
  exact hf₁.HolderWith_of_le_of_le hf₂ hrs hst
