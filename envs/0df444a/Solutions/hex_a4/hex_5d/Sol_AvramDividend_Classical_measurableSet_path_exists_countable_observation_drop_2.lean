-- Prove2me | solution 2 for AvramDividend.Classical.measurableSet_path_exists_countable_observation_drop
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:12:05.692486+00:00
-- url     : https://prove2.me/submissions/38c66888-8686-48fa-ba65-051f9b513645

import Mathlib.Probability.IdentDistrib
import Mathlib.MeasureTheory.MeasurableSpace.Constructions

open MeasureTheory Set
open scoped NNReal ENNReal
theorem solution
    {ι : Type*} [Countable ι]
    (u v : ι → ℝ≥0) (r : ℝ) :
    MeasurableSet {f : (ℝ≥0 → ℝ) | ∃ i : ι, r < f (u i) - f (v i)} := by
  first
  | fun_prop
  | continuity
  | measurability
  | (intro; fun_prop)
  | simp_all
  | aesop
