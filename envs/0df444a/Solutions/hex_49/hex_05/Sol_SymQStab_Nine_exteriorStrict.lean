-- Prove2me | solution 1 for SymQStab.Nine.exteriorStrict
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T04:15:09.663557+00:00
-- url     : https://prove2.me/submissions/4e9d8b12-d41b-4502-a34f-eee0244e33fb
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_c7.hex_6a.Def_SymQStabSpec
import Definitions.hex_6f.hex_fc.Def_SymQStabStructure
import Theorems.hex_92.hex_6d.Thm_SymQStab_Nine_exteriorLow
import Theorems.hex_6f.hex_d6.Thm_SymQStab_Nine_exteriorHigh

open SymQStab.Spec (expect IsBalanced IsBoolean IsBounded IsDictator noiseKernel noiseOp D deficit Sq F9 h2 HalfEndpointOne HalfHighRhoBoolean HalfHighRhoBooleanEq HalfHighRhoBounded HalfHighRhoBoundedEq HalfFullBoolean HalfFullBooleanEq HalfFullBounded HalfFullBoundedEq BalancedCKBounded BalancedCKBoundedEq QHalfToOneBounded QHalfToOneBoundedEq QOneToTwoBounded QOneToTwoBoundedEq Q9AtNineBoolean Q9AtNineBounded Q9AtNineBoundedEq Q9Interval29Boolean Q9Interval19Boolean Q9Interval19Bounded Q9Interval19BoundedEq)
open SymQStab.Structure (IsMonotone chi fc W1 R_old R_star DictatorInequality EqualityOnlyDictators HalfOrderQuarter HalfOrderQuarterEquality HalfOrderOld HalfOrderOldEquality HalfOrderStar HalfOrderStarEquality MonotoneQ9Strict MonotoneSlabStrict Q9Slabs SlabCover SlabTransitivity InteriorStrict ExteriorStrict)

theorem solution :
    ExteriorStrict := by
  intro N g ρ hbal hbool hmono hndict hpos hlt1 hreg
  rcases hreg with hlow | hhigh
  · exact SymQStab.Nine.exteriorLow N g ρ hbal hbool hmono hndict hpos hlow
  · exact SymQStab.Nine.exteriorHigh N g ρ hbal hbool hmono hndict hhigh hlt1
