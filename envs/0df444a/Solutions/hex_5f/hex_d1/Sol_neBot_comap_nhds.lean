-- Prove2me | solution 1 for neBot_comap_nhds
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-11-28T11:28:40.509388+00:00
-- url     : https://prove2.me/submissions/d473c94f-6e80-4257-a2a0-083d62c8a3d6

import Mathlib.Topology.MetricSpace.HolderNorm



open Bornology Filter

open scoped NNReal ENNReal Topology

variable {X Y : Type*} [PseudoEMetricSpace X] [PseudoEMetricSpace Y] [CompleteSpace Y]
    {C r : ℝ≥0} {s : Set X} {f : s → Y}

set_option autoImplicit false

theorem solution (hs : Dense s) (x : X) : ((𝓝 x).comap ((↑) : s → X)).NeBot := by
  exact mem_closure_iff_comap_neBot.mp (hs x)

