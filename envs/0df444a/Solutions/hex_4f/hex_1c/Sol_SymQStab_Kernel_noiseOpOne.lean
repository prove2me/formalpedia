-- Prove2me | solution 1 for SymQStab.Kernel.noiseOpOne
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-10T01:55:16.898702+00:00
-- url     : https://prove2.me/submissions/b7080db3-c3b2-4c03-bc07-71204519f419

import Definitions.hex_c7.hex_6a.Def_SymQStabSpec
import Definitions.hex_6f.hex_fc.Def_SymQStabStructure

open SymQStab.Spec (expect IsBalanced IsBoolean IsBounded IsDictator noiseKernel noiseOp D deficit Sq F9 h2 HalfEndpointOne HalfHighRhoBoolean HalfHighRhoBooleanEq HalfHighRhoBounded HalfHighRhoBoundedEq HalfFullBoolean HalfFullBooleanEq HalfFullBounded HalfFullBoundedEq BalancedCKBounded BalancedCKBoundedEq QHalfToOneBounded QHalfToOneBoundedEq QOneToTwoBounded QOneToTwoBoundedEq Q9AtNineBoolean Q9AtNineBounded Q9AtNineBoundedEq Q9Interval29Boolean Q9Interval19Boolean Q9Interval19Bounded Q9Interval19BoundedEq)
open SymQStab.Structure (IsMonotone chi fc W1 R_old R_star DictatorInequality EqualityOnlyDictators HalfOrderQuarter HalfOrderQuarterEquality HalfOrderOld HalfOrderOldEquality HalfOrderStar HalfOrderStarEquality MonotoneQ9Strict MonotoneSlabStrict Q9Slabs SlabCover SlabTransitivity InteriorStrict ExteriorStrict)

theorem solution : ∀ (N : ℕ) (f : (Fin N → Bool) → ℝ) (x : Fin N → Bool),
    noiseOp (N := N) 1 f x = f x := by 
  intro N f x
  unfold noiseOp
  have hk : ∀ y : Fin N → Bool, noiseKernel (N := N) 1 x y = if x = y then 1 else 0 := by
    intro y
    have hstep : ∀ i : Fin N,
        (if x i = y i then (1 + 1) / 2 else (1 - 1) / 2 : ℝ) = if x i = y i then 1 else 0 := by
      intro i
      split_ifs <;> norm_num
    have hprod : noiseKernel (N := N) 1 x y
        = ∏ i : Fin N, (if x i = y i then (1 : ℝ) else 0) := by
      unfold noiseKernel
      refine Finset.prod_congr (s₁ := Finset.univ) (s₂ := Finset.univ) rfl ?_
      intro i _
      exact hstep i
    rw [hprod]
    by_cases h : x = y
    · subst h
      have h1 : (∏ i : Fin N, (if x i = x i then (1 : ℝ) else 0)) = 1 := by
        apply Finset.prod_eq_one
        intro i _
        simp
      rw [h1]
      simp
    · obtain ⟨i, hi⟩ : ∃ i : Fin N, x i ≠ y i := by
        by_contra hc
        push Not at hc
        exact h (funext (fun i => hc i))
      have hz : (∏ i : Fin N, (if x i = y i then (1 : ℝ) else 0)) = 0 := by
        rw [Finset.prod_eq_zero (s := (Finset.univ : Finset (Fin N)))
          (f := fun j => if x j = y j then (1 : ℝ) else 0) (Finset.mem_univ i) (by simp [hi])]
      rw [hz]
      simp [h]
  simp_rw [hk]
  have h3 := Finset.sum_eq_single_of_mem (s := (Finset.univ : Finset (Fin N → Bool)))
    (f := fun y => (if x = y then (1 : ℝ) else 0) * f y) x (Finset.mem_univ x)
    (fun y hy hne => by
      have hne' : x ≠ y := Ne.symm hne
      by_cases h : x = y
      · exact False.elim (absurd h hne')
      · simp [h])
  rw [h3]
  simp
