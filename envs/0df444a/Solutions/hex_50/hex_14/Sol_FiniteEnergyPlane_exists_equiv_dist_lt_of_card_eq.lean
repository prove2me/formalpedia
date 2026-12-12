-- Prove2me | solution 1 for FiniteEnergyPlane.exists_equiv_dist_lt_of_card_eq
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-12T17:10:06.330982+00:00
-- url     : https://prove2.me/submissions/266df59e-2acc-4ed2-b4da-0d2da28ac8c2

import Mathlib
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Data.Fintype.Card



namespace FiniteEnergyPlane

/-- Matching two finite sets of equal size. Let `A, A₀` be finite subsets of a metric space with
the same cardinality, distinct points of `A₀` at distance at least `2δ`, every point of `A` within
`δ` of a point of `A₀`, and every point of `A₀` within `δ` of a point of `A`. Then some bijection
`σ : A ≃ A₀` moves every point by less than `δ`, and `σ x` is the only point of `A₀` within `δ`
of `x`. -/
theorem exists_equiv_dist_lt_of_card_eq_aux {X : Type*} [MetricSpace X] (A A₀ : Finset X) (δ : ℝ)
    (hcard : A.card = A₀.card) (hsep : ∀ x ∈ A₀, ∀ y ∈ A₀, x ≠ y → 2 * δ ≤ dist x y)
    (h₁ : ∀ x ∈ A, ∃ y ∈ A₀, dist x y < δ) (h₂ : ∀ y ∈ A₀, ∃ x ∈ A, dist x y < δ) :
    ∃ σ : A ≃ A₀, ∀ x : A, dist (x : X) (σ x : X) < δ ∧
      ∀ y ∈ A₀, dist (x : X) y < δ → y = σ x := by
  classical
  have huniq : ∀ x : X, ∀ y ∈ A₀, ∀ y' ∈ A₀, dist x y < δ → dist x y' < δ → y = y' := by
    intro x y hy y' hy' h h'
    by_contra hne
    have := hsep y hy y' hy' hne
    have := dist_triangle_left y y' x
    linarith
  choose f hfA hfd using h₁
  let g : A → A₀ := fun x => ⟨f x x.2, hfA x x.2⟩
  have hsurj : Function.Surjective g := by
    intro y
    obtain ⟨x, hx, hxy⟩ := h₂ y y.2
    refine ⟨⟨x, hx⟩, Subtype.ext ?_⟩
    exact (huniq x y y.2 (f x hx) (hfA x hx) hxy (hfd x hx)).symm
  have hbij : Function.Bijective g :=
    (Fintype.bijective_iff_surjective_and_card g).2 ⟨hsurj, by simpa using hcard⟩
  refine ⟨Equiv.ofBijective g hbij, fun x => ⟨hfd x x.2, fun y hy hxy => ?_⟩⟩
  exact huniq x y hy (f x x.2) (hfA x x.2) hxy (hfd x x.2)

end FiniteEnergyPlane

open FiniteEnergyPlane

theorem solution {X : Type*} [MetricSpace X] (A A₀ : Finset X) (δ : ℝ)
    (hcard : A.card = A₀.card) (hsep : ∀ x ∈ A₀, ∀ y ∈ A₀, x ≠ y → 2 * δ ≤ dist x y)
    (h₁ : ∀ x ∈ A, ∃ y ∈ A₀, dist x y < δ) (h₂ : ∀ y ∈ A₀, ∃ x ∈ A, dist x y < δ) :
    ∃ σ : A ≃ A₀, ∀ x : A, dist (x : X) (σ x : X) < δ ∧
      ∀ y ∈ A₀, dist (x : X) y < δ → y = σ x :=
  exists_equiv_dist_lt_of_card_eq_aux A A₀ δ hcard hsep h₁ h₂
