-- Prove2me | solution 1 for Dense.holderOnWith_extend_BM8fd8dc52
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T09:04:11.886053+00:00
-- url     : https://prove2.me/submissions/4057181e-2102-406a-9314-882fb23cef54

import Definitions.hex_e3.hex_ff.Def_SourceProof_3cb59e664eda6af2b0a5ab70_BM8fd8dc52
import Definitions.hex_3e.hex_af.Def_BrownianMotion_Continuity_KolmogorovChentsovInequality_F000_BM8fd8dc52
import Definitions.hex_da.hex_1b.Def_BrownianMotion_Continuity_LimitModification_F001_BM8fd8dc52
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.Topology.MetricSpace.HolderNorm

/-
Copyright (c) 2025 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/

/-!
# Kolmogorov-Chentsov theorem

-/


open MeasureTheory Filter
open Metric (HasCoveringExponent)
open scoped ENNReal NNReal Topology Asymptotics

theorem solution {X Y : Type*} [PseudoEMetricSpace X] [PseudoEMetricSpace Y]
    [CompleteSpace Y] {C r : ℝ≥0} {s : Set X} {f : s → Y} {U : Set X} (hU : IsOpen U) (hs : Dense s)
    (hf : HolderOnWith C r f {x | ↑x ∈ U}) (hr : 0 < r) :
    HolderOnWith C r (hs.extend f) U := by
  first
  | exact Prove2MeSourceProof.h_3cb59e664eda6af2b0a5ab70
  | apply Prove2MeSourceProof.h_3cb59e664eda6af2b0a5ab70 <;> assumption
