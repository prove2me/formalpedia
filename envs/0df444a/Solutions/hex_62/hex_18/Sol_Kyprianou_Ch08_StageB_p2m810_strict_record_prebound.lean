-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.p2m810_strict_record_prebound
-- status  : ACCEPTED   (disprove)
-- author  : @DerDachDecker
-- created : 2026-12-01T01:16:34.217+00:00
-- url     : https://prove2.me/submissions/7d2c74a1-685a-449c-bc08-702a2b4e2c32

import Definitions.hex_66.hex_c0.Def_Kyprianou_Ch08_StageCFoundation_D
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
open MeasureTheory ProbabilityTheory Set Filter Topology
open Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution : ¬ (∀ (f : ℝ≥0 → ℝ) (a : ℝ) (u : ℝ≥0),
      f 0 ≤ a → f u < a → ContinuousWithinAt f (Ici u) u →
      ((u : WithTop ℝ≥0) < tauPlus (fun t (_ : Unit) => f t) a ()) ↔
      (∀ t : ℝ≥0, t < u → f t ≤ a)) := by
  intro h
  have h1 := (h (fun _ => 1) 0 1).mp (fun h0 => absurd h0 (by norm_num)) 0 one_pos
  norm_num at h1
