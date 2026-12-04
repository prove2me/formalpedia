-- Prove2me | solution 1 for MindUpload.HumanFlux.quadraticFeature_recoverableFromReferencedSubset_iff
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-04T20:34:30.733459+00:00
-- url     : https://prove2.me/submissions/e8036df3-2be0-47b0-9169-902581855869

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open scoped BigOperators

theorem solution
    {I : Type*} [Fintype I] [DecidableEq I]
    (O : Finset I) (c : I → I → ℝ) (symm : ∀ i j, c i j = c j i) :
    let Q := fun x : I → ℝ => ∑ i, ∑ j, c i j * x i * x j
    (∀ x y : I → ℝ, (∃ r : ℝ, ∀ i ∈ O, x i - y i = r) → Q x = Q y) ↔
    (∀ i, (∑ j, c i j) = 0) ∧ (∀ j, j ∉ O → ∀ i, c i j = 0) := by
  intro Q
  -- polarization: Q (x + v) = Q x + Q v + 2 ∑ᵢ ∑ⱼ cᵢⱼ xᵢ vⱼ
  have hexp : ∀ x v : I → ℝ, Q (x + v) = Q x + Q v + 2 * ∑ i, ∑ j, c i j * x i * v j := by
    intro x v
    have hc : ∑ i, ∑ j, c i j * v i * x j = ∑ i, ∑ j, c i j * x i * v j := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [symm]; ring
    simp only [Q, Pi.add_apply]
    have : ∀ i j, c i j * (x i + v i) * (x j + v j)
        = c i j * x i * x j + c i j * v i * v j + c i j * x i * v j + c i j * v i * x j :=
      fun i j => by ring
    simp only [this, Finset.sum_add_distrib, hc]
    ring
  have hB1 : ∀ i j, ∑ a, ∑ b, c a b * (Pi.single i (1:ℝ) : I → ℝ) a * (Pi.single j (1:ℝ) : I → ℝ) b
      = c i j := by
    intro i j
    simp [Pi.single_apply]
  have hB2 : ∀ i, ∑ a, ∑ b, c a b * (Pi.single i (1:ℝ) : I → ℝ) a * (fun _ => (1:ℝ)) b
      = ∑ b, c i b := by
    intro i
    simp [Pi.single_apply]
  have hQ1 : ∀ j, Q (Pi.single j 1) = c j j := fun j => hB1 j j
  have hQ0 : Q 0 = 0 := by simp [Q]
  have hQone : Q (fun _ => 1) = ∑ i, ∑ j, c i j := by simp [Q]
  constructor
  · intro h
    have hcol : ∀ j, j ∉ O → ∀ i, c i j = 0 := by
      intro j hj i
      have hsingle : ∀ w : I → ℝ, Q (w + Pi.single j 1) = Q w := fun w =>
        h _ _ ⟨0, fun k hk => by
          have : k ≠ j := fun e => hj (e ▸ hk)
          simp [this]⟩
      have hjj : c j j = 0 := by
        have := hsingle 0; rw [zero_add, hQ1, hQ0] at this; exact this
      have := hsingle (Pi.single i 1)
      rw [hexp, hB1, hQ1 i, hQ1 j, hjj] at this
      linarith
    refine ⟨?_, hcol⟩
    have hconst : ∀ w : I → ℝ, Q (w + fun _ => 1) = Q w := fun w =>
      h _ _ ⟨1, fun k _ => by simp⟩
    have hS : ∑ i, ∑ j, c i j = 0 := by
      have := hconst 0; rw [zero_add, hQone, hQ0] at this; exact this
    intro i
    have := hconst (Pi.single i 1)
    rw [hexp, hB2, hQone, hS] at this
    linarith
  · rintro ⟨hrow, hcol⟩ x y ⟨r, hr⟩
    have hL : ∀ i, ∑ j, c i j * x j = ∑ j, c i j * y j := by
      intro i
      have : ∑ j, c i j * (x j - y j) = ∑ j, c i j * r := by
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hj : j ∈ O
        · rw [hr j hj]
        · rw [hcol j hj i]; ring
      rw [← Finset.sum_mul, hrow i, zero_mul] at this
      simp only [mul_sub, Finset.sum_sub_distrib] at this
      linarith
    have key : ∀ u w : I → ℝ, ∑ i, ∑ j, c i j * u i * w j = ∑ i, u i * ∑ j, c i j * w j := by
      intro u w
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    have hsw : ∑ i, ∑ j, c i j * x i * y j = ∑ i, ∑ j, c i j * y i * x j := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [symm]; ring
    show ∑ i, ∑ j, c i j * x i * x j = ∑ i, ∑ j, c i j * y i * y j
    calc ∑ i, ∑ j, c i j * x i * x j = ∑ i, ∑ j, c i j * x i * y j := by
          rw [key, key]; simp only [hL]
      _ = ∑ i, ∑ j, c i j * y i * x j := hsw
      _ = ∑ i, ∑ j, c i j * y i * y j := by rw [key, key]; simp only [hL]
