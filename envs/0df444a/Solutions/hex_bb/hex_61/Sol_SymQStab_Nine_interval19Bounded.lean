-- Prove2me | solution 1 for SymQStab.Nine.interval19Bounded
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-10T04:32:33.971732+00:00
-- url     : https://prove2.me/submissions/7b2fd137-4897-4f75-a19b-ea56d97038ea
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_c7.hex_6a.Def_SymQStabSpec
import Definitions.hex_6f.hex_fc.Def_SymQStabStructure
import Theorems.hex_b9.hex_5c.Thm_SymQStab_Nine_booleanWeak
import Theorems.hex_44.hex_85.Thm_SymQStab_Nine_f9IffSq9
import Theorems.hex_29.hex_67.Thm_SymQStab_Nine_intervalLift
import Theorems.hex_f7.hex_32.Thm_SymQStab_Nine_intervalBoundedLift
import Theorems.hex_39.hex_f0.Thm_SymQStab_Nine_sqConvex

open SymQStab.Spec (expect IsBalanced IsBoolean IsBounded IsDictator noiseKernel noiseOp D deficit Sq F9 h2 HalfEndpointOne HalfHighRhoBoolean HalfHighRhoBooleanEq HalfHighRhoBounded HalfHighRhoBoundedEq HalfFullBoolean HalfFullBooleanEq HalfFullBounded HalfFullBoundedEq BalancedCKBounded BalancedCKBoundedEq QHalfToOneBounded QHalfToOneBoundedEq QOneToTwoBounded QOneToTwoBoundedEq Q9AtNineBoolean Q9AtNineBounded Q9AtNineBoundedEq Q9Interval29Boolean Q9Interval19Boolean Q9Interval19Bounded Q9Interval19BoundedEq)
open SymQStab.Structure (IsMonotone chi fc W1 R_old R_star DictatorInequality EqualityOnlyDictators HalfOrderQuarter HalfOrderQuarterEquality HalfOrderOld HalfOrderOldEquality HalfOrderStar HalfOrderStarEquality MonotoneQ9Strict MonotoneSlabStrict Q9Slabs SlabCover SlabTransitivity InteriorStrict ExteriorStrict)

theorem solution : Q9Interval19Bounded := by
  intro N f ρ q hbal hbd hρ hq1 hq9
  have h9b : ∀ (N : ℕ) (f : (Fin N → Bool) → ℝ) (ρ : ℝ),
      IsBalanced f → IsBoolean f → |ρ| ≤ 1 →
      expect (fun x => Sq 9 (noiseOp ρ f x)) ≤ Sq 9 |ρ| := by
    intro N f ρ hbal hbool hρ
    exact (SymQStab.Nine.f9IffSq9 N f ρ).mp
      (SymQStab.Nine.booleanWeak N f ρ hbal hbool hρ)
  have hInt := SymQStab.Nine.intervalLift h9b
  have hBoolq : ∀ (N : ℕ) (f : (Fin N → Bool) → ℝ) (ρ : ℝ),
      IsBalanced f → IsBoolean f → |ρ| ≤ 1 →
      expect (fun x => Sq q (noiseOp ρ f x)) ≤ Sq q |ρ| :=
    fun N f ρ hbal hbool hρ => hInt N f ρ q hbal hbool hρ hq1 hq9
  exact SymQStab.Nine.intervalBoundedLift q hq1 (SymQStab.Nine.sqConvex q hq1)
    hBoolq N f ρ hbal hbd hρ
