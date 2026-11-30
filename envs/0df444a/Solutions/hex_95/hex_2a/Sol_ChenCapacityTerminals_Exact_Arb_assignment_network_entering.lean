-- Prove2me | solution 1 for ChenCapacityTerminals.Exact.Arb.assignment_network_entering
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T17:43:25.993805+00:00
-- url     : https://prove2.me/submissions/51d8bf65-d9b2-42e5-abe6-71083e62ab50

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

set_option autoImplicit false

open Finset in
theorem arb_identity_aux {V E : Type} [DecidableEq V] (edges : Finset E) (p₁ p₂ : E → V)
    (c s : E → ℝ) (q : ℝ) (U : Finset V) :
    -- entering capacity of `U` in the directed assignment network
    ((U.sum fun x => q - edges.sum fun e =>
        (if p₁ e = x then s e else 0) + (if p₂ e = x then c e - s e else 0)) +
      (edges.sum fun e => if p₂ e ∉ U ∧ p₁ e ∈ U then s e else 0) +
      (edges.sum fun e => if p₁ e ∉ U ∧ p₂ e ∈ U then c e - s e else 0)) =
    q * U.card - edges.sum fun e => if p₁ e ∈ U ∧ p₂ e ∈ U then c e else 0 := by
  have hA : (U.sum fun x => edges.sum fun e =>
        (if p₁ e = x then s e else 0) + (if p₂ e = x then c e - s e else 0)) =
      edges.sum fun e => (if p₁ e ∈ U then s e else 0) + (if p₂ e ∈ U then c e - s e else 0) := by
    rw [sum_comm]
    apply sum_congr rfl
    intro e _
    rw [sum_add_distrib]
    congr 1
    · rw [sum_ite_eq]
    · rw [sum_ite_eq]
  rw [sum_sub_distrib, hA, sum_const, nsmul_eq_mul]
  have key : ∀ e ∈ edges,
      -((if p₁ e ∈ U then s e else 0) + (if p₂ e ∈ U then c e - s e else 0)) +
        (if p₂ e ∉ U ∧ p₁ e ∈ U then s e else 0) +
        (if p₁ e ∉ U ∧ p₂ e ∈ U then c e - s e else 0) =
      -(if p₁ e ∈ U ∧ p₂ e ∈ U then c e else 0) := by
    intro e _
    by_cases h1 : p₁ e ∈ U <;> by_cases h2 : p₂ e ∈ U <;> simp [h1, h2]
  have := sum_congr rfl key
  simp only [sum_add_distrib, sum_neg_distrib] at this
  rw [sum_add_distrib, mul_comm]
  linarith

open Finset in
theorem solution {V E : Type} [DecidableEq V] (edges : Finset E) (p₁ p₂ : E → V)
    (c s : E → ℝ) (q : ℝ) :
    (∀ U : Finset V,
      ((U.sum fun x => q - edges.sum fun e =>
          (if p₁ e = x then s e else 0) + (if p₂ e = x then c e - s e else 0)) +
        (edges.sum fun e => if p₂ e ∉ U ∧ p₁ e ∈ U then s e else 0) +
        (edges.sum fun e => if p₁ e ∉ U ∧ p₂ e ∈ U then c e - s e else 0)) =
      q * U.card - edges.sum fun e => if p₁ e ∈ U ∧ p₂ e ∈ U then c e else 0) ∧
    (∀ U : Finset V,
      q * U.card - (edges.sum fun e => if p₁ e ∈ U ∧ p₂ e ∈ U then c e else 0) < q ↔
        q * ((U.card : ℝ) - 1) < edges.sum fun e => if p₁ e ∈ U ∧ p₂ e ∈ U then c e else 0) ∧
    ((∀ e ∈ edges, p₁ e ≠ p₂ e) → ∀ x : V,
      q * ({x} : Finset V).card -
        (edges.sum fun e => if p₁ e ∈ ({x} : Finset V) ∧ p₂ e ∈ ({x} : Finset V) then c e else 0) = q) := by
  refine ⟨fun U => arb_identity_aux edges p₁ p₂ c s q U, fun U => ?_, fun hl x => ?_⟩
  · constructor <;> intro h <;> nlinarith
  · have : (edges.sum fun e =>
        if p₁ e ∈ ({x} : Finset V) ∧ p₂ e ∈ ({x} : Finset V) then c e else 0) = 0 := by
      apply sum_eq_zero
      intro e he
      rw [if_neg]
      simp only [mem_singleton]
      rintro ⟨h1, h2⟩
      exact hl e he (h1.trans h2.symm)
    rw [this, card_singleton]
    simp
