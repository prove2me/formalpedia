-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.genericZeroNormalisation
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T11:54:01.173996+00:00
-- url     : https://prove2.me/submissions/f0d52c72-9c74-4e17-a978-baa37c573525

import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Measure.Map
import Mathlib.Topology.ContinuousOn
import Mathlib.Tactic

set_option autoImplicit false
open MeasureTheory
open scoped NNReal

/-- The pointwise-zero modification of a real process agrees with the source
process simultaneously at all nonnegative times, almost surely. -/
theorem solution
    {Ω E : Type} [MeasurableSpace Ω] [MeasurableSpace E] [Zero E]
    (P : Measure Ω) (X : NNReal → Ω → E)
    (hzero : ∀ᵐ ω ∂P, X 0 ω = 0) :
    ∀ᵐ ω ∂P, ∀ t : NNReal,
      (if t = 0 then (0 : E) else X t ω) = X t ω := by
  filter_upwards [hzero] with ω hω
  intro t
  by_cases ht : t = 0
  · subst t
    simp [hω]
  · simp [ht]
