-- Prove2me | solution 1 for MindUpload.WiringControls.twoSidedMarginalControl_readoutInvariant_iff
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-04T09:03:12.070352+00:00
-- url     : https://prove2.me/submissions/de5d9302-7013-43a8-9d65-c332663f9079

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
open scoped BigOperators
namespace MindUpload.WiringControls

theorem twoSidedMarginalControl_readoutInvariant_iff
    {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (i₀ : I) (j₀ : J) (c : I → J → ℝ) :
    (∀ A B : I → J → ℝ,
      (∀ i j, 0 ≤ A i j) → (∀ i j, 0 ≤ B i j) →
      (∀ i, (∑ j, A i j) = (∑ j, B i j)) →
      (∀ j, (∑ i, A i j) = (∑ i, B i j)) →
      (∑ i, ∑ j, c i j * A i j) = (∑ i, ∑ j, c i j * B i j)) ↔
    (∃ u : I → ℝ, ∃ v : J → ℝ, ∀ i j, c i j = u i + v j) := by
  have expand : ∀ (u : I → ℝ) (v : J → ℝ) (A : I → J → ℝ),
      (∑ i, ∑ j, (u i + v j) * A i j) = (∑ i, u i * ∑ j, A i j) + ∑ j, v j * ∑ i, A i j := by
    intro u v A
    simp only [add_mul, Finset.sum_add_distrib, Finset.mul_sum]
    rw [Finset.sum_comm (f := fun i j => v j * A i j)]
  constructor
  · intro H
    refine ⟨fun i => c i j₀, fun j => c i₀ j - c i₀ j₀, fun i j => ?_⟩
    let δ : I → I → ℝ := fun a b => if a = b then 1 else 0
    let ε : J → J → ℝ := fun a b => if a = b then 1 else 0
    have h := H (fun a b => δ a i * ε b j + δ a i₀ * ε b j₀)
      (fun a b => δ a i * ε b j₀ + δ a i₀ * ε b j)
      (fun a b => by simp only [δ, ε]; split_ifs <;> norm_num)
      (fun a b => by simp only [δ, ε]; split_ifs <;> norm_num)
      (fun a => by simp [δ, ε, Finset.sum_add_distrib])
      (fun b => by simp [δ, ε, Finset.sum_add_distrib]; exact add_comm _ _)
    simp only [δ, ε, mul_add, Finset.sum_add_distrib] at h
    simp only [mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq',
      Finset.sum_ite_eq, Finset.mem_univ, if_true] at h
    linarith
  · rintro ⟨u, v, huv⟩ A B _ _ hr hc
    have e1 : (∑ i, ∑ j, c i j * A i j) = ∑ i, ∑ j, (u i + v j) * A i j := by
      simp only [huv]
    have e2 : (∑ i, ∑ j, c i j * B i j) = ∑ i, ∑ j, (u i + v j) * B i j := by
      simp only [huv]
    rw [e1, e2, expand, expand]
    simp only [hr, hc]
end MindUpload.WiringControls

open MindUpload.WiringControls in
theorem solution
    {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (i₀ : I) (j₀ : J) (c : I → J → ℝ) :
    (∀ A B : I → J → ℝ,
      (∀ i j, 0 ≤ A i j) → (∀ i j, 0 ≤ B i j) →
      (∀ i, (∑ j, A i j) = (∑ j, B i j)) →
      (∀ j, (∑ i, A i j) = (∑ i, B i j)) →
      (∑ i, ∑ j, c i j * A i j) = (∑ i, ∑ j, c i j * B i j)) ↔
    (∃ u : I → ℝ, ∃ v : J → ℝ, ∀ i j, c i j = u i + v j) :=
  MindUpload.WiringControls.twoSidedMarginalControl_readoutInvariant_iff i₀ j₀ c
