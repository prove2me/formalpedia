-- Prove2me | solution 1 for MemHolder.mono_u0027__p2m_007295443398
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T14:21:01.596971+00:00
-- url     : https://prove2.me/submissions/1b96eac2-1b44-469a-af64-d073841ad8c4

import Definitions.hex_bf.hex_ef.Def_SourceProof_007295443398266e4b8a54b3
import Mathlib.Topology.MetricSpace.HolderNorm



open Bornology Filter

open scoped NNReal ENNReal Topology

variable {X Y : Type*} [PseudoEMetricSpace X] [PseudoEMetricSpace Y] [CompleteSpace Y]
    {C r : ℝ≥0} {s : Set X} {f : s → Y}

theorem solution {X Y : Type*} [PseudoEMetricSpace X] [PseudoEMetricSpace Y]
    {f : X → Y} {r s : ℝ≥0} (hf : MemHolder r f) (hs : s ≤ r) {C' : ℝ≥0}
    (hX : ∀ x y : X, edist x y ≤ C') :
    MemHolder s f := by
  first
  | exact Prove2MeSourceProof.h_007295443398266e4b8a54b3
  | apply Prove2MeSourceProof.h_007295443398266e4b8a54b3 <;> assumption
