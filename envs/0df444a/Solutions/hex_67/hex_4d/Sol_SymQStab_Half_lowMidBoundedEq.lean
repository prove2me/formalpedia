-- Prove2me | solution 1 for SymQStab.Half.lowMidBoundedEq
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T04:15:10.29316+00:00
-- url     : https://prove2.me/submissions/fe0473b5-eb69-4009-947e-afbf653730f2
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_c7.hex_6a.Def_SymQStabSpec
import Definitions.hex_6f.hex_fc.Def_SymQStabStructure
import Theorems.hex_16.hex_0c.Thm_SymQStab_Half_regime1Eq
import Theorems.hex_ac.hex_56.Thm_SymQStab_Half_regime23Eq

open SymQStab.Spec (expect IsBalanced IsBoolean IsBounded IsDictator noiseKernel noiseOp D deficit Sq F9 h2)
open SymQStab.Structure (IsMonotone chi fc W1 R_old R_star DictatorInequality EqualityOnlyDictators HalfOrderQuarter HalfOrderQuarterEquality HalfOrderOld HalfOrderOldEquality HalfOrderStar HalfOrderStarEquality MonotoneQ9Strict MonotoneSlabStrict Q9Slabs SlabCover SlabTransitivity InteriorStrict ExteriorStrict)

theorem solution :
    HalfOrderOldEquality := by
  intro N f ρ hbal hbdd hpos hle
  rcases le_or_gt |ρ| (1 / 4) with h1 | h23
  · exact SymQStab.Half.regime1Eq N f ρ hbal hbdd hpos h1
  · exact SymQStab.Half.regime23Eq N f ρ hbal hbdd h23 hle
