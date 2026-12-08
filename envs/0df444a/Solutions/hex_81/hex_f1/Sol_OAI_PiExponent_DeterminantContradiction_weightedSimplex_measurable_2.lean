-- Prove2me | solution 2 for OAI.PiExponent.DeterminantContradiction.weightedSimplex_measurable
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T00:04:42.373427+00:00
-- url     : https://prove2.me/submissions/5d1cdfc4-07fd-4d7e-be5c-f6ba2318f6ea

import Definitions.hex_84.hex_63.Def_OAI_PiExponent_TruncatedPolynomialJets
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
open OAI.PiExponent OAI.PiExponent.DeterminantContradiction
open Filter Topology
open scoped BigOperators
theorem solution {m : Nat} (w : Fin m → Real) (A : Real) :
    MeasurableSet
      {x : Fin m → Real | (∀ i, 0 ≤ x i) ∧ ∑ i : Fin m, w i * x i ≤ A} := by 
  first | continuity | measurability | simp
