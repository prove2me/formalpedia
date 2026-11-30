-- Prove2me | solution 1 for ActuarialValuation.pgUpperTail_antitone
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-10-12T19:07:11.273728+00:00
-- url     : https://prove2.me/submissions/a98ea48c-2e32-451b-85cb-8a9d8c47767b

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Definitions.hex_e7.hex_b5.Def_actuarial_pgPointMass
import Definitions.hex_70.hex_b8.Def_actuarial_pgConvolve
import Definitions.hex_45.hex_2e.Def_actuarial_pgFold
import Definitions.hex_b8.hex_85.Def_actuarial_pgAggregate
import Definitions.hex_3a.hex_17.Def_actuarial_pgAggregateCDF
import Definitions.hex_a0.hex_1e.Def_actuarial_pgUpperTail

set_option pp.explicit true
set_option pp.fullNames true
set_option pp.universes true

open ActuarialValuation

theorem solution (p f : ℕ → ℝ) (m k : ℕ)
    (hp : ∀ j, 0 ≤ p j) (hf : ∀ j, 0 ≤ f j) :
    pgUpperTail p f m (k+1) ≤ pgUpperTail p f m k := by
  have hfold (n : ℕ) : ∀ x, 0 ≤ pgFold f n x := by
    induction n with
    | zero =>
      intro x
      by_cases hx : x = 0
      · simp [pgFold, pgPointMass, hx]
      · simp [pgFold, pgPointMass, hx]
    | succ n ih =>
      intro x
      change 0 ≤ pgConvolve f (pgFold f n) x
      unfold pgConvolve
      refine Finset.sum_nonneg ?_
      intro j hj
      exact mul_nonneg (hf j) (ih (x - j))
  have hagg (x : ℕ) : 0 ≤ pgAggregate p f m x := by
    unfold pgAggregate
    refine Finset.sum_nonneg ?_
    intro j hj
    exact mul_nonneg (hp j) (hfold j x)
  have hcdf : pgAggregateCDF p f m k ≤ pgAggregateCDF p f m (k+1) := by
    simp only [pgAggregateCDF, Finset.sum_range_succ]
    exact le_add_of_nonneg_right (hagg (k+1))
  unfold pgUpperTail
  linarith
