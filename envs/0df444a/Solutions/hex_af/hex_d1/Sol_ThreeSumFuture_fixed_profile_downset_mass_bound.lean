-- Prove2me | solution 1 for ThreeSumFuture.fixed_profile_downset_mass_bound
-- status  : ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-11-28T13:47:38.866949+00:00
-- url     : https://prove2.me/submissions/48f2cdc2-c630-4ee2-a20d-a1e373b4ed1c

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic

open scoped BigOperators

theorem solution {I A : Type} [Fintype I] [Fintype A] [Preorder A]
    (weight : A → ℝ) (hnonneg : ∀ a, 0 ≤ weight a)
    (hsum : ∑ a : A, weight a = 1) (hmono : Antitone weight)
    (profile : Finset (I → A)) (mass : ℝ)
    (hprofile : ∀ q ∈ profile, ∏ i : I, weight (q i) = mass)
    (downset : Finset (I → A))
    (hdownset : ∀ p ∈ downset, ∃ q ∈ profile, ∀ i : I, p i ≤ q i) :
    (downset.card : ℝ) * mass ≤ 1 := by
  classical
  calc
    (downset.card : ℝ) * mass = ∑ p ∈ downset, mass := by simp
    _ ≤ ∑ p ∈ downset, ∏ i : I, weight (p i) := by
      apply Finset.sum_le_sum
      intro p hp
      obtain ⟨q, hq, hle⟩ := hdownset p hp
      rw [← hprofile q hq]
      exact Finset.prod_le_prod (fun i _ => hnonneg (q i)) (fun i _ => hmono (hle i))
    _ ≤ ∑ p : I → A, ∏ i : I, weight (p i) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      intro p _ _
      exact Finset.prod_nonneg (fun i _ => hnonneg (p i))
    _ = 1 := by
      rw [← Fintype.prod_sum]
      simp [hsum]
