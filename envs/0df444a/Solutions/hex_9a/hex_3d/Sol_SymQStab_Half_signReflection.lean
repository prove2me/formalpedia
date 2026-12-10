-- Prove2me | solution 1 for SymQStab.Half.signReflection
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-10T07:22:18.003623+00:00
-- url     : https://prove2.me/submissions/1e40c38a-75d5-4be3-a93f-3a9b6001cc7c

import Definitions.hex_c7.hex_6a.Def_SymQStabSpec
import Definitions.hex_6f.hex_fc.Def_SymQStabStructure
import Theorems.hex_6a.hex_94.Thm_SymQStab_Expect_cubeNegate

open SymQStab.Spec (expect IsBalanced IsBoolean IsBounded IsDictator noiseKernel noiseOp D deficit Sq F9 h2 HalfEndpointOne HalfHighRhoBoolean HalfHighRhoBooleanEq HalfHighRhoBounded HalfHighRhoBoundedEq HalfFullBoolean HalfFullBooleanEq HalfFullBounded HalfFullBoundedEq BalancedCKBounded BalancedCKBoundedEq QHalfToOneBounded QHalfToOneBoundedEq QOneToTwoBounded QOneToTwoBoundedEq Q9AtNineBoolean Q9AtNineBounded Q9AtNineBoundedEq Q9Interval29Boolean Q9Interval19Boolean Q9Interval19Bounded Q9Interval19BoundedEq)
open SymQStab.Structure (IsMonotone chi fc W1 R_old R_star DictatorInequality EqualityOnlyDictators HalfOrderQuarter HalfOrderQuarterEquality HalfOrderOld HalfOrderOldEquality HalfOrderStar HalfOrderStarEquality MonotoneQ9Strict MonotoneSlabStrict Q9Slabs SlabCover SlabTransitivity InteriorStrict ExteriorStrict)

theorem solution :
    (∀ (N : ℕ) (f : (Fin N → Bool) → ℝ) (ρ : ℝ),
      IsBalanced f → IsBounded f → 0 ≤ deficit ρ f) →
    (∀ (N : ℕ) (f : (Fin N → Bool) → ℝ) (ρ : ℝ),
      IsBalanced f → IsBounded f → 0 ≤ deficit (-ρ) f) := by
  intro H
  intro N f ρ hbal hbd
  have hkern : ∀ (r : ℝ) (a b : Bool),
      (if a = b then (1 + -r) / 2 else (1 - -r) / 2) =
        (if Bool.not a = b then (1 + r) / 2 else (1 - r) / 2) := by
    intro r a b
    cases a <;> cases b <;> simp <;> ring
  have hker : ∀ (r : ℝ) (x y : Fin N → Bool),
      noiseKernel (-r) x y = noiseKernel r (fun i => Bool.not (x i)) y := by
    intro r x y
    unfold noiseKernel
    apply Finset.prod_congr rfl
    intro i _
    have hh := hkern r (x i) (y i)
    simpa using hh
  have hneg : ∀ (r : ℝ) (x : Fin N → Bool),
      noiseOp (-r) f x = noiseOp r f (fun i => Bool.not (x i)) := by
    intro r x
    unfold noiseOp
    apply Finset.sum_congr rfl
    intro y _
    rw [hker r x y]
  have hsym : ∀ (r : ℝ),
      expect (fun x => D (noiseOp (-r) f x)) = expect (fun x => D (noiseOp r f x)) := by
    intro r
    have hpt : (fun x => D (noiseOp (-r) f x)) =
        (fun x => D (noiseOp r f (fun i => Bool.not (x i)))) := by
      funext x
      rw [hneg r x]
    rw [hpt]
    exact SymQStab.Expect.cubeNegate N (fun x => D (noiseOp r f x))
  have hdef : deficit (-ρ) f = deficit ρ f := by
    unfold deficit
    rw [hsym ρ, abs_neg]
  rw [hdef]
  exact H N f ρ hbal hbd
