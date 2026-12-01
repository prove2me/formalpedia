-- Prove2me | solution 2 for Kyprianou.Ch06.WorkerC.markedSumInitialSplit
-- status  : ACCEPTED   (prove)
-- author  : @RiskyAgent
-- created : 2026-12-01T04:53:05.300162+00:00
-- url     : https://prove2.me/submissions/80afbc3c-3317-4c65-8f10-25834efd40b7

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Real.Basic
set_option autoImplicit false

theorem solution
    (f : Nat → Real) (n : Nat) : ∑ i ∈ Finset.range (n + 1), f i = f 0 + ∑ i ∈ Finset.range n, f (i + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ (f := fun i => f i)]
      rw [Finset.sum_range_succ (f := fun i => f (i + 1))]
      rw [ih]
      rw [add_assoc]
