-- Prove2me | solution 1 for SymQStab.Expect.cubeNegate
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-10T05:43:15.961363+00:00
-- url     : https://prove2.me/submissions/b9583334-62a5-4683-a9da-64b289b1386a

import Definitions.hex_c7.hex_6a.Def_SymQStabSpec
import Definitions.hex_6f.hex_fc.Def_SymQStabStructure

open SymQStab.Spec (expect IsBalanced IsBoolean IsBounded IsDictator noiseKernel noiseOp D deficit Sq F9 h2 HalfEndpointOne HalfHighRhoBoolean HalfHighRhoBooleanEq HalfHighRhoBounded HalfHighRhoBoundedEq HalfFullBoolean HalfFullBooleanEq HalfFullBounded HalfFullBoundedEq BalancedCKBounded BalancedCKBoundedEq QHalfToOneBounded QHalfToOneBoundedEq QOneToTwoBounded QOneToTwoBoundedEq Q9AtNineBoolean Q9AtNineBounded Q9AtNineBoundedEq Q9Interval29Boolean Q9Interval19Boolean Q9Interval19Bounded Q9Interval19BoundedEq)
open SymQStab.Structure (IsMonotone chi fc W1 R_old R_star DictatorInequality EqualityOnlyDictators HalfOrderQuarter HalfOrderQuarterEquality HalfOrderOld HalfOrderOldEquality HalfOrderStar HalfOrderStarEquality MonotoneQ9Strict MonotoneSlabStrict Q9Slabs SlabCover SlabTransitivity InteriorStrict ExteriorStrict)

theorem solution :
    ∀ (N : ℕ) (g : (Fin N → Bool) → ℝ),
      expect (fun x => g (fun i => !x i)) = expect g := by
  intro N g
  unfold expect
  congr 1
  let e : (Fin N → Bool) ≃ (Fin N → Bool) :=
    { toFun := fun x => fun i => !x i
      invFun := fun x => fun i => !x i
      left_inv := by
        intro x
        funext i
        simp
      right_inv := by
        intro x
        funext i
        simp }
  exact Equiv.sum_comp e g
