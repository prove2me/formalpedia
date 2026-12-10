-- Prove2me | solution 1 for SymQStab.mainSymmetricQStability
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-10T00:53:31.615657+00:00
-- url     : https://prove2.me/submissions/f777919c-7cdd-4316-b96d-8be152743c14
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_c7.hex_6a.Def_SymQStabSpec
import Definitions.hex_6f.hex_fc.Def_SymQStabStructure
import Theorems.hex_6a.hex_0e.Thm_SymQStab_Half_fullBounded
import Theorems.hex_00.hex_d6.Thm_SymQStab_Half_fullBoundedEq
import Theorems.hex_5c.hex_18.Thm_SymQStab_Nine_q9Bounded
import Theorems.hex_1e.hex_9c.Thm_SymQStab_Nine_q9BoundedEq
import Theorems.hex_bb.hex_61.Thm_SymQStab_Nine_interval19Bounded
import Theorems.hex_e6.hex_9f.Thm_SymQStab_Nine_interval19BoundedEq

open SymQStab.Spec (expect IsBalanced IsBoolean IsBounded IsDictator noiseKernel noiseOp D deficit Sq F9 h2 HalfEndpointOne HalfHighRhoBoolean HalfHighRhoBooleanEq HalfHighRhoBounded HalfHighRhoBoundedEq HalfFullBoolean HalfFullBooleanEq HalfFullBounded HalfFullBoundedEq BalancedCKBounded BalancedCKBoundedEq QHalfToOneBounded QHalfToOneBoundedEq QOneToTwoBounded QOneToTwoBoundedEq Q9AtNineBoolean Q9AtNineBounded Q9AtNineBoundedEq Q9Interval29Boolean Q9Interval19Boolean Q9Interval19Bounded Q9Interval19BoundedEq)
open SymQStab.Structure (IsMonotone chi fc W1 R_old R_star DictatorInequality EqualityOnlyDictators HalfOrderQuarter HalfOrderQuarterEquality HalfOrderOld HalfOrderOldEquality HalfOrderStar HalfOrderStarEquality MonotoneQ9Strict MonotoneSlabStrict Q9Slabs SlabCover SlabTransitivity InteriorStrict ExteriorStrict)

/--
The mission goal is the conjunction of the six headline propositions of the trusted
specification module, one per child card: the half-order inequality with its equality
cases at $q = 1/2$, the sharp endpoint at $q = 9$ with its equality cases, and the
interval consequence on $q \in [1, 9]$ with its equality cases.
-/

theorem solution :
    HalfFullBounded ∧ HalfFullBoundedEq ∧
    Q9AtNineBounded ∧ Q9AtNineBoundedEq ∧
    Q9Interval19Bounded ∧ Q9Interval19BoundedEq  := by
  refine ⟨SymQStab.Half.fullBounded, ?_⟩
  refine ⟨SymQStab.Half.fullBoundedEq, ?_⟩
  refine ⟨SymQStab.Nine.q9Bounded, ?_⟩
  refine ⟨SymQStab.Nine.q9BoundedEq, ?_⟩
  refine ⟨SymQStab.Nine.interval19Bounded, ?_⟩
  exact SymQStab.Nine.interval19BoundedEq
