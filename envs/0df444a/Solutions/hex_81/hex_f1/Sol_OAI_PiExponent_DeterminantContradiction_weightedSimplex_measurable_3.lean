-- Prove2me | solution 3 for OAI.PiExponent.DeterminantContradiction.weightedSimplex_measurable
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:52:33.67951+00:00
-- url     : https://prove2.me/submissions/334bc892-55cb-4960-adfe-cdd8637bc93f

import Definitions.hex_84.hex_63.Def_OAI_PiExponent_TruncatedPolynomialJets
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
open OAI.PiExponent OAI.PiExponent.DeterminantContradiction
open Filter Topology
open scoped BigOperators
theorem solution {m : Nat} (w : Fin m → Real) (A : Real) :
    MeasurableSet
      {x : Fin m → Real | (∀ i, 0 ≤ x i) ∧ ∑ i : Fin m, w i * x i ≤ A} := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
