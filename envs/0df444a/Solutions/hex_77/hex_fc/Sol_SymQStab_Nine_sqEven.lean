-- Prove2me | solution 1 for SymQStab.Nine.sqEven
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-10T05:43:17.79019+00:00
-- url     : https://prove2.me/submissions/cf076b16-c414-4e8b-8ab3-a2e234434c19

import Definitions.hex_c7.hex_6a.Def_SymQStabSpec
import Definitions.hex_6f.hex_fc.Def_SymQStabStructure

open SymQStab.Spec (expect IsBalanced IsBoolean IsBounded IsDictator noiseKernel noiseOp D deficit Sq F9 h2 HalfEndpointOne HalfHighRhoBoolean HalfHighRhoBooleanEq HalfHighRhoBounded HalfHighRhoBoundedEq HalfFullBoolean HalfFullBooleanEq HalfFullBounded HalfFullBoundedEq BalancedCKBounded BalancedCKBoundedEq QHalfToOneBounded QHalfToOneBoundedEq QOneToTwoBounded QOneToTwoBoundedEq Q9AtNineBoolean Q9AtNineBounded Q9AtNineBoundedEq Q9Interval29Boolean Q9Interval19Boolean Q9Interval19Bounded Q9Interval19BoundedEq)
open SymQStab.Structure (IsMonotone chi fc W1 R_old R_star DictatorInequality EqualityOnlyDictators HalfOrderQuarter HalfOrderQuarterEquality HalfOrderOld HalfOrderOldEquality HalfOrderStar HalfOrderStarEquality MonotoneQ9Strict MonotoneSlabStrict Q9Slabs SlabCover SlabTransitivity InteriorStrict ExteriorStrict)

theorem solution : ∀ (q t : ℝ), Sq q (-t) = Sq q t := by
  intro q t
  have h1 : (1 + -t) / 2 = (1 - t) / 2 := by ring
  have h2 : (1 - -t) / 2 = (1 + t) / 2 := by ring
  unfold Sq
  rw [h1, h2]
  ring
