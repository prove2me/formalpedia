-- Prove2me | solution 2 for QEC.Coding.ProbabilisticConstruction.measurableSet_avoid
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:26:31.273594+00:00
-- url     : https://prove2.me/submissions/ef181285-ed9a-4448-92fd-47921ac2d246

import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic
import Definitions.hex_60.hex_0c.Def_QEC_Coding_ProbabilisticConstruction_LocalLemma
set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.ProbabilisticConstruction
open MeasureTheory ProbabilityTheory
open scoped BigOperators
variable {Ω I : Type*} [MeasurableSpace Ω] [Fintype I] [DecidableEq I]
theorem solution (B : I → Set Ω) (hB : ∀ i, MeasurableSet (B i))
    (S : Finset I) : MeasurableSet (avoid B S) := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold avoid; first | fun_prop | continuity | measurability | simp_all | aesop)
