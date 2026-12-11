-- Prove2me | solution 1 for SymQStab.Half.highRhoBounded
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T03:11:53.791934+00:00
-- url     : https://prove2.me/submissions/3cbb217c-3479-4abc-b1a9-7537a4235b80
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_c7.hex_6a.Def_SymQStabSpec
import Definitions.hex_6f.hex_fc.Def_SymQStabStructure
import Theorems.hex_53.hex_6a.Thm_SymQStab_Half_regime4
import Theorems.hex_cd.hex_ae.Thm_SymQStab_Half_endpointOne

open SymQStab.Spec (expect IsBalanced IsBoolean IsBounded IsDictator noiseKernel noiseOp D deficit Sq F9 h2 HalfEndpointOne HalfHighRhoBoolean HalfHighRhoBooleanEq HalfHighRhoBounded HalfHighRhoBoundedEq HalfFullBoolean HalfFullBooleanEq HalfFullBounded HalfFullBoundedEq BalancedCKBounded BalancedCKBoundedEq QHalfToOneBounded QHalfToOneBoundedEq QOneToTwoBounded QOneToTwoBoundedEq Q9AtNineBoolean Q9AtNineBounded Q9AtNineBoundedEq Q9Interval29Boolean Q9Interval19Boolean Q9Interval19Bounded Q9Interval19BoundedEq)
open SymQStab.Structure (IsMonotone chi fc W1 R_old R_star DictatorInequality EqualityOnlyDictators HalfOrderQuarter HalfOrderQuarterEquality HalfOrderOld HalfOrderOldEquality HalfOrderStar HalfOrderStarEquality MonotoneQ9Strict MonotoneSlabStrict Q9Slabs SlabCover SlabTransitivity InteriorStrict ExteriorStrict)

theorem solution :
    HalfHighRhoBounded := by
  intro N f ρ hbal hbdd hlo hhi
  rcases eq_or_lt_of_le hhi with h1 | hlt1
  · exact (SymQStab.Half.endpointOne N f ρ hbal hbdd h1).1
  · exact SymQStab.Half.regime4 N f ρ hbal hbdd hlo hlt1
