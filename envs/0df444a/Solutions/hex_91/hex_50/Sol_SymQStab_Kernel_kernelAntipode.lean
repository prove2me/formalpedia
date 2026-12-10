-- Prove2me | solution 1 for SymQStab.Kernel.kernelAntipode
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-10T01:55:16.359161+00:00
-- url     : https://prove2.me/submissions/2549168d-ae88-4ce9-9508-3195c67064a5

import Definitions.hex_c7.hex_6a.Def_SymQStabSpec
import Definitions.hex_6f.hex_fc.Def_SymQStabStructure

open SymQStab.Spec (expect IsBalanced IsBoolean IsBounded IsDictator noiseKernel noiseOp D deficit Sq F9 h2 HalfEndpointOne HalfHighRhoBoolean HalfHighRhoBooleanEq HalfHighRhoBounded HalfHighRhoBoundedEq HalfFullBoolean HalfFullBooleanEq HalfFullBounded HalfFullBoundedEq BalancedCKBounded BalancedCKBoundedEq QHalfToOneBounded QHalfToOneBoundedEq QOneToTwoBounded QOneToTwoBoundedEq Q9AtNineBoolean Q9AtNineBounded Q9AtNineBoundedEq Q9Interval29Boolean Q9Interval19Boolean Q9Interval19Bounded Q9Interval19BoundedEq)
open SymQStab.Structure (IsMonotone chi fc W1 R_old R_star DictatorInequality EqualityOnlyDictators HalfOrderQuarter HalfOrderQuarterEquality HalfOrderOld HalfOrderOldEquality HalfOrderStar HalfOrderStarEquality MonotoneQ9Strict MonotoneSlabStrict Q9Slabs SlabCover SlabTransitivity InteriorStrict ExteriorStrict)

theorem solution : ∀ (N : ℕ) (x y : Fin N → Bool),
    noiseKernel (N := N) (-1) x y = if y = (fun i => !(x i)) then 1 else 0 := by 
  intro N x y
  have hstep : ∀ i : Fin N,
      (if x i = y i then (1 + (-1)) / 2 else (1 - (-1)) / 2 : ℝ) = if x i = y i then 0 else 1 := by
    intro i
    split_ifs <;> norm_num
  have hprod : noiseKernel (N := N) (-1) x y
      = ∏ i : Fin N, (if x i = y i then (0 : ℝ) else 1) := by
    unfold noiseKernel
    refine Finset.prod_congr (s₁ := Finset.univ) (s₂ := Finset.univ) rfl ?_
    intro i _
    exact hstep i
  rw [hprod]
  by_cases h : y = (fun i => !(x i))
  · subst h
    have h1 : (∏ j : Fin N, (if x j = !(x j) then (0 : ℝ) else 1)) = 1 := by
      apply Finset.prod_eq_one
      intro j _
      cases hj : x j <;> simp [hj]
    rw [h1]
    simp
  · obtain ⟨i, hi⟩ : ∃ i : Fin N, y i ≠ !(x i) := by
      by_contra hc
      push Not at hc
      exact h (funext (fun i => hc i))
    have hxy : x i = y i := by
      by_contra hc
      have hne : y i = !(x i) := by
        cases hxi : x i <;> cases hyi : y i <;> simp_all
      exact absurd hne hi
    have hz : (∏ j : Fin N, (if x j = y j then (0 : ℝ) else 1)) = 0 := by
      rw [Finset.prod_eq_zero (s := (Finset.univ : Finset (Fin N)))
        (f := fun j => if x j = y j then (0 : ℝ) else 1) (Finset.mem_univ i) (by simp [hxy])]
    rw [hz]
    simp [h]
