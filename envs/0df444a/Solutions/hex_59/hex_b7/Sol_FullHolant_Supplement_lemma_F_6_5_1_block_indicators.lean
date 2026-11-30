-- Prove2me | solution 1 for FullHolant.Supplement.lemma_F_6_5_1_block_indicators
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T09:36:16.914866+00:00
-- url     : https://prove2.me/submissions/c797afb8-c6de-4e2a-972c-3fbccdf592c8

import Mathlib

set_option autoImplicit false

theorem solution
    {V : Type} [DecidableEq V] (π : Finset (Finset V))
    (hdisj : (π : Set (Finset V)).PairwiseDisjoint id) (hne : ∀ C ∈ π, C.Nonempty) :
    (∀ C ∈ π, ∀ S ⊆ π, S.Nonempty → S.biUnion id ⊆ C → S.biUnion id = C) ∧
    (∀ S ⊆ π, S.Nonempty →
      (∀ S' ⊆ π, S'.Nonempty → S'.biUnion id ⊆ S.biUnion id → S'.biUnion id = S.biUnion id) →
      ∃ C ∈ π, S.biUnion id = C) ∧
    (!![1, 1; 1, -1] : Matrix (Fin 2) (Fin 2) ℂ).transpose * !![0, 1; 1, 0] * !![1, 1; 1, -1] =
      (2 : ℂ) • !![1, 0; 0, -1] := by
  refine ⟨?_, ?_, ?_⟩
  · intro C hC S hS hSne hsub
    obtain ⟨D, hD⟩ := hSne
    have hDC : D ⊆ C := fun x hx => hsub (Finset.mem_biUnion.2 ⟨D, hD, hx⟩)
    have hDeq : D = C := by
      by_contra hne'
      have := hdisj (hS hD) hC hne'
      obtain ⟨x, hx⟩ := hne D (hS hD)
      exact Finset.disjoint_left.1 this hx (hDC hx)
    apply Finset.Subset.antisymm hsub
    intro x hx
    exact Finset.mem_biUnion.2 ⟨D, hD, hDeq ▸ hx⟩
  · intro S hS hSne hmin
    obtain ⟨C, hC⟩ := hSne
    refine ⟨C, hS hC, ?_⟩
    have h1 : ({C} : Finset (Finset V)).biUnion id ⊆ S.biUnion id := by
      intro x hx
      simp only [Finset.singleton_biUnion, id] at hx
      exact Finset.mem_biUnion.2 ⟨C, hC, hx⟩
    have := hmin {C} (by simpa using hS hC) (Finset.singleton_nonempty C) h1
    simp only [Finset.singleton_biUnion, id] at this
    exact this.symm
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct] <;> norm_num
