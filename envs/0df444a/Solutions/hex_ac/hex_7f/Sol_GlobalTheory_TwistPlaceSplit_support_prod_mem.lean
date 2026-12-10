-- Prove2me | solution 1 for GlobalTheory.TwistPlaceSplit.support_prod_mem
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T17:52:39.369675+00:00
-- url     : https://prove2.me/submissions/764748e6-8151-4aa2-a436-9584bdebc7d1

import Mathlib

theorem solution {G ι : Type} [AddCommMonoid G] (M : AddSubmonoid G) (s : Finset ι) (g : ι → G →₀ ℂ)
    (h : ∀ i ∈ s, ∀ y ∈ (g i).support, y ∈ M) :
    ∀ y ∈ (∏ i ∈ s, AddMonoidAlgebra.ofCoeff (g i)).coeff.support, y ∈ M := by
  classical
  have hmul : ∀ a b : AddMonoidAlgebra ℂ G, (∀ y ∈ a.coeff.support, y ∈ M) → (∀ y ∈ b.coeff.support, y ∈ M) →
      ∀ y ∈ (a * b).coeff.support, y ∈ M := by
    intro a b ha hb y hy
    have hc : (a * b).coeff = a.coeff.sum fun g c => b.coeff.sum fun h d => Finsupp.single (g + h) (c * d) := by
      simp [AddMonoidAlgebra.mul_def]
    rw [hc] at hy
    obtain ⟨u, hu, hy⟩ := Finset.mem_biUnion.mp (Finsupp.support_finset_sum hy)
    obtain ⟨v, hv, hy⟩ := Finset.mem_biUnion.mp (Finsupp.support_finset_sum hy)
    have := Finsupp.support_single_subset hy
    rw [Finset.mem_singleton] at this
    rw [this]; exact M.add_mem (ha u hu) (hb v hv)
  have hone : ∀ y ∈ (1 : AddMonoidAlgebra ℂ G).coeff.support, y ∈ M := by
    intro y hy
    have : (1 : AddMonoidAlgebra ℂ G).coeff = Finsupp.single 0 1 := by simp [AddMonoidAlgebra.one_def]
    rw [this] at hy
    have := Finsupp.support_single_subset hy
    rw [Finset.mem_singleton] at this
    rw [this]; exact M.zero_mem
  induction s using Finset.induction_on with
  | empty => simpa using hone
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact hmul _ _ (by simpa using h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
