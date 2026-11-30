-- Prove2me | solution 1 for closedEBall_add_closedEBall
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T17:21:25.10213+00:00
-- url     : https://prove2.me/submissions/d5ecbcb9-c03d-4f4e-964d-efcc9f6c67ee

import Definitions.hex_01.hex_40.Def_SourceProof_f563fdf33ea75d4b392b5c47
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.Order.CompletePartialOrder
import Mathlib.Topology.MetricSpace.MetricSeparated



open ENNReal NNReal

open Metric in
open scoped Pointwise in
theorem solution {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [ProperSpace E] (x y : E) (r s : ℝ≥0∞) :
    closedEBall x r + closedEBall y s = closedEBall (x + y) (r + s) := by
  first
  | exact Prove2MeSourceProof.h_f563fdf33ea75d4b392b5c47
  | apply Prove2MeSourceProof.h_f563fdf33ea75d4b392b5c47 <;> assumption
