-- Prove2me | solution 1 for ChenCapacityTerminals.Exact.Arb.zero_weight_case
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T02:30:15.515843+00:00
-- url     : https://prove2.me/submissions/3b9489d0-3857-4222-8db7-4e0ea02e3450

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

set_option autoImplicit false

open Finset in
theorem solution {V E : Type} [DecidableEq V] (edges : Finset E) (x y : E → V) (c : E → ℕ)
    (hzero : edges.sum c = 0) :
    -- every density ratio c(E[U]) / (|U| - 1) over sets with |U| ≥ 2 vanishes ...
    (∀ U : Finset V, 2 ≤ U.card →
      (((edges.filter fun e => x e ∈ U ∧ y e ∈ U).sum c : ℕ) : ℝ) / ((U.card : ℝ) - 1) = 0) ∧
    -- ... so any two distinct vertices attain the maximum (the fractional arboricity 0),
    (∀ a b : V, a ≠ b → ∀ U : Finset V, 2 ≤ U.card →
      (((edges.filter fun e => x e ∈ U ∧ y e ∈ U).sum c : ℕ) : ℝ) / ((U.card : ℝ) - 1) ≤
        (((edges.filter fun e => x e ∈ ({a, b} : Finset V) ∧ y e ∈ ({a, b} : Finset V)).sum c : ℕ) : ℝ) /
          ((({a, b} : Finset V).card : ℝ) - 1)) ∧
    -- and the integral arboricity ⌈Γ_f⌉ = ⌈0⌉ is zero
    ⌈(0 : ℝ)⌉ = 0 := by
  have hsub : ∀ U : Finset V, ((edges.filter fun e => x e ∈ U ∧ y e ∈ U).sum c) = 0 := by
    intro U
    apply Nat.eq_zero_of_le_zero
    calc ((edges.filter fun e => x e ∈ U ∧ y e ∈ U).sum c) ≤ edges.sum c :=
          sum_le_sum_of_subset (filter_subset _ _)
      _ = 0 := hzero
  have h1 : ∀ U : Finset V, 2 ≤ U.card →
      (((edges.filter fun e => x e ∈ U ∧ y e ∈ U).sum c : ℕ) : ℝ) / ((U.card : ℝ) - 1) = 0 := by
    intro U _
    rw [hsub U]; simp
  refine ⟨h1, ?_, by simp⟩
  intro a b hab U hU
  have h2 : 2 ≤ ({a, b} : Finset V).card := by rw [card_pair hab]
  rw [h1 U hU, h1 _ h2]
