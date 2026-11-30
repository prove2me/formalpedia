-- Prove2me | solution 1 for HolderOnWith.mono_right_u0027__p2m_c6dad7fb9f5b
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T13:48:26.103089+00:00
-- url     : https://prove2.me/submissions/49108b85-fb47-4ca0-bb34-49ad8ee85d42

import Definitions.hex_46.hex_05.Def_SourceProof_c6dad7fb9f5b1d6233b8cb2c
import Mathlib.Topology.MetricSpace.HolderNorm



open Bornology Filter

open scoped NNReal ENNReal Topology

variable {X Y : Type*} [PseudoEMetricSpace X] [PseudoEMetricSpace Y] [CompleteSpace Y]
    {C r : ℝ≥0} {s : Set X} {f : s → Y}

theorem solution {X Y : Type*} [PseudoEMetricSpace X] [PseudoEMetricSpace Y]
    {f : X → Y} {C r s : ℝ≥0} {t : Set X} (hf : HolderOnWith C r f t) (hs : s ≤ r)
    {C' : ℝ≥0} (ht : ∀ ⦃x⦄, x ∈ t → ∀ ⦃y⦄, y ∈ t → edist x y ≤ C') :
    ∃ C', HolderOnWith C' s f t := by
  first
  | exact Prove2MeSourceProof.h_c6dad7fb9f5b1d6233b8cb2c
  | apply Prove2MeSourceProof.h_c6dad7fb9f5b1d6233b8cb2c <;> assumption
