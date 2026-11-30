-- Prove2me | solution 1 for ChenCapacityTerminals.Exact.Batch.entering_submodular_eq4
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T14:59:18.265189+00:00
-- url     : https://prove2.me/submissions/4264c2c7-9d26-44cc-a368-25359d4a8766

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

set_option autoImplicit false

open Finset in
theorem solution {V E : Type} [DecidableEq V] (arcs : Finset E) (tl hd : E → V) (c : E → ℝ)
    (hc : ∀ e ∈ arcs, 0 ≤ c e) (U : ℝ) (J B : Finset V)
    (hB : ∀ X : Finset V,
      (arcs.sum fun e => if tl e ∉ B ∧ hd e ∈ B then c e else 0) - U * (J ∩ B).card ≤
      (arcs.sum fun e => if tl e ∉ X ∧ hd e ∈ X then c e else 0) - U * (J ∩ X).card) :
    (∀ S T : Finset V,
      (arcs.sum fun e => if tl e ∉ S ∪ T ∧ hd e ∈ S ∪ T then c e else 0) +
      (arcs.sum fun e => if tl e ∉ S ∩ T ∧ hd e ∈ S ∩ T then c e else 0) ≤
      (arcs.sum fun e => if tl e ∉ S ∧ hd e ∈ S then c e else 0) +
      (arcs.sum fun e => if tl e ∉ T ∧ hd e ∈ T then c e else 0)) ∧
    ∀ S : Finset V,
      U * (J ∩ (S \ B)).card ≤
      (arcs.sum fun e => if tl e ∉ S ∧ hd e ∈ S then c e else 0) -
      (arcs.sum fun e => if tl e ∉ S ∩ B ∧ hd e ∈ S ∩ B then c e else 0) := by
  have sub : ∀ S T : Finset V,
      (arcs.sum fun e => if tl e ∉ S ∪ T ∧ hd e ∈ S ∪ T then c e else 0) +
      (arcs.sum fun e => if tl e ∉ S ∩ T ∧ hd e ∈ S ∩ T then c e else 0) ≤
      (arcs.sum fun e => if tl e ∉ S ∧ hd e ∈ S then c e else 0) +
      (arcs.sum fun e => if tl e ∉ T ∧ hd e ∈ T then c e else 0) := by
    intro S T
    rw [← sum_add_distrib, ← sum_add_distrib]
    apply sum_le_sum
    intro e he
    have h0 := hc e he
    by_cases a1 : tl e ∈ S <;> by_cases a2 : tl e ∈ T <;> by_cases b1 : hd e ∈ S <;>
      by_cases b2 : hd e ∈ T <;> simp [mem_union, mem_inter, a1, a2, b1, b2, h0]
  refine ⟨sub, fun S => ?_⟩
  have h1 := hB (B ∪ S)
  have hcard : (J ∩ (B ∪ S)).card = (J ∩ B).card + (J ∩ (S \ B)).card := by
    rw [← card_union_of_disjoint]
    · congr 1; ext x; simp only [mem_inter, mem_union, mem_sdiff]; tauto
    · rw [disjoint_left]; intro x hx hx'
      simp only [mem_inter, mem_sdiff] at hx hx'; exact hx'.2.2 hx.2
  have h2 := sub B S
  rw [inter_comm B S] at h2
  rw [hcard] at h1
  push_cast at h1
  linarith
