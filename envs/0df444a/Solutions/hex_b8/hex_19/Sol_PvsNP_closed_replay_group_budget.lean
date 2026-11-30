-- Prove2me | solution 1 for PvsNP.closed_replay_group_budget
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-11-27T22:01:38.688429+00:00
-- url     : https://prove2.me/submissions/ec57d1ca-dc2d-4b19-b7e1-d3e76241758f

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

set_option autoImplicit false

theorem solution {Group : Type*} (closed : Finset Group)
    (bits visits : Group → ℕ) (bitCap visitCap : ℕ)
    (closedLarge : ∀ g ∈ closed, bitCap ≤ 2 * bits g ∨ visitCap ≤ 2 * visits g) :
    closed.card * (bitCap * visitCap) ≤
      2 * (∑ g ∈ closed, bits g) * visitCap +
      2 * (∑ g ∈ closed, visits g) * bitCap := by
  have charge (g : Group) (hg : g ∈ closed) :
      bitCap * visitCap ≤ (2 * bits g) * visitCap + (2 * visits g) * bitCap := by
    rcases closedLarge g hg with enoughBits | enoughVisits
    · exact (Nat.mul_le_mul_right visitCap enoughBits).trans (Nat.le_add_right _ _)
    · rw [Nat.mul_comm bitCap visitCap]
      exact (Nat.mul_le_mul_right bitCap enoughVisits).trans (Nat.le_add_left _ _)
  calc
    _ = ∑ _g ∈ closed, bitCap * visitCap := by simp
    _ ≤ ∑ g ∈ closed, ((2 * bits g) * visitCap + (2 * visits g) * bitCap) :=
      Finset.sum_le_sum charge
    _ = _ := by rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
      ← Finset.mul_sum, ← Finset.mul_sum]
