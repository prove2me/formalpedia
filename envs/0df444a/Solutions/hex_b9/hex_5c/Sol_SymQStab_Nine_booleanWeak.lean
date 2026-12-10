-- Prove2me | solution 1 for SymQStab.Nine.booleanWeak
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-10T04:47:41.293293+00:00
-- url     : https://prove2.me/submissions/d7ee6790-f406-4ab2-b257-2cedc4352ac7
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_c7.hex_6a.Def_SymQStabSpec
import Definitions.hex_6f.hex_fc.Def_SymQStabStructure
import Theorems.hex_f6.hex_ed.Thm_SymQStab_Nine_booleanStrict
import Theorems.hex_0c.hex_a7.Thm_SymQStab_Nine_convexEvenLift

open SymQStab.Spec (expect IsBalanced IsBoolean IsBounded IsDictator noiseKernel noiseOp D deficit Sq F9 h2 HalfEndpointOne HalfHighRhoBoolean HalfHighRhoBooleanEq HalfHighRhoBounded HalfHighRhoBoundedEq HalfFullBoolean HalfFullBooleanEq HalfFullBounded HalfFullBoundedEq BalancedCKBounded BalancedCKBoundedEq QHalfToOneBounded QHalfToOneBoundedEq QOneToTwoBounded QOneToTwoBoundedEq Q9AtNineBoolean Q9AtNineBounded Q9AtNineBoundedEq Q9Interval29Boolean Q9Interval19Boolean Q9Interval19Bounded Q9Interval19BoundedEq)
open SymQStab.Structure (IsMonotone chi fc W1 R_old R_star DictatorInequality EqualityOnlyDictators HalfOrderQuarter HalfOrderQuarterEquality HalfOrderOld HalfOrderOldEquality HalfOrderStar HalfOrderStarEquality MonotoneQ9Strict MonotoneSlabStrict Q9Slabs SlabCover SlabTransitivity InteriorStrict ExteriorStrict)

theorem solution :
    ∀ (N : ℕ) (f : (Fin N → Bool) → ℝ) (ρ : ℝ),
      IsBalanced f → IsBoolean f → |ρ| ≤ 1 →
      expect (fun x => F9 (noiseOp ρ f x)) ≤ F9 |ρ| := by
  intro N f ρ hbal hbool hρ1
  have h := SymQStab.Nine.convexEvenLift
    (fun N f ρ hbal hbool hdict h0 h1 =>
      SymQStab.Nine.booleanStrict N f ρ hbal hbool hdict h0 h1)
  have hbd : IsBounded f := by
    intro x
    rcases hbool x with h | h
    · simp [h]
    · simp [h]
  exact h.1 N f ρ hbal hbd hρ1
