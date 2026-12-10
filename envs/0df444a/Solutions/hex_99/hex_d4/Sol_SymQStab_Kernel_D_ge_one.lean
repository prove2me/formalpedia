-- Prove2me | solution 1 for SymQStab.Kernel.D_ge_one
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-10T01:09:24.116888+00:00
-- url     : https://prove2.me/submissions/7dda4817-2190-41e5-a822-f4d439d0f231

import Definitions.hex_c7.hex_6a.Def_SymQStabSpec
import Definitions.hex_6f.hex_fc.Def_SymQStabStructure

open SymQStab.Spec (expect IsBalanced IsBoolean IsBounded IsDictator noiseKernel noiseOp D deficit Sq F9 h2 HalfEndpointOne HalfHighRhoBoolean HalfHighRhoBooleanEq HalfHighRhoBounded HalfHighRhoBoundedEq HalfFullBoolean HalfFullBooleanEq HalfFullBounded HalfFullBoundedEq BalancedCKBounded BalancedCKBoundedEq QHalfToOneBounded QHalfToOneBoundedEq QOneToTwoBounded QOneToTwoBoundedEq Q9AtNineBoolean Q9AtNineBounded Q9AtNineBoundedEq Q9Interval29Boolean Q9Interval19Boolean Q9Interval19Bounded Q9Interval19BoundedEq)
open SymQStab.Structure (IsMonotone chi fc W1 R_old R_star DictatorInequality EqualityOnlyDictators HalfOrderQuarter HalfOrderQuarterEquality HalfOrderOld HalfOrderOldEquality HalfOrderStar HalfOrderStarEquality MonotoneQ9Strict MonotoneSlabStrict Q9Slabs SlabCover SlabTransitivity InteriorStrict ExteriorStrict)

theorem solution : ∀ t : ℝ, 1 ≤ D t := by
  intro t
  have hA : 0 ≤ 1 + Real.sqrt (1 - t ^ 2) := by
    have := Real.sqrt_nonneg (1 - t ^ 2)
    linarith
  have h2 : (1 : ℝ) ≤ 1 + Real.sqrt (1 - t ^ 2) := by
    have := Real.sqrt_nonneg (1 - t ^ 2)
    linarith
  have hiff : (1 : ℝ) ≤ Real.sqrt (1 + Real.sqrt (1 - t ^ 2)) ↔
      (1 : ℝ) ^ 2 ≤ 1 + Real.sqrt (1 - t ^ 2) := Real.le_sqrt (by norm_num) hA
  have : (1 : ℝ) ≤ Real.sqrt (1 + Real.sqrt (1 - t ^ 2)) := hiff.mpr (by linarith)
  simpa [D] using this
