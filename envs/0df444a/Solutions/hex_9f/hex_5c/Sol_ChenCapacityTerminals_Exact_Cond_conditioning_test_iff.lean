-- Prove2me | solution 1 for ChenCapacityTerminals.Exact.Cond.conditioning_test_iff
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T15:41:33.544346+00:00
-- url     : https://prove2.me/submissions/d161fcca-4c38-4ad7-b087-03485944c387

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

set_option autoImplicit false

open Finset in
theorem solution {V : Type} [DecidableEq V] (N : Finset V) (f : Finset V → ℝ) (b : V → ℝ) (η : ℝ) :
    (∀ X ⊆ N, η * N.sum b ≤ f X + η * (N \ X).sum b) ↔ (∀ X ⊆ N, η * X.sum b ≤ f X) := by
  have key : ∀ X ⊆ N, N.sum b = (N \ X).sum b + X.sum b := fun X hX => (sum_sdiff hX).symm
  constructor
  · intro h X hX
    have := h X hX
    rw [key X hX, mul_add] at this
    linarith
  · intro h X hX
    have := h X hX
    rw [key X hX, mul_add]
    linarith
