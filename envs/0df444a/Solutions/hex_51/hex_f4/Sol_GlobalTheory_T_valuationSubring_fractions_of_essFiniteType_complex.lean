-- Prove2me | solution 1 for GlobalTheory.T.valuationSubring_fractions_of_essFiniteType_complex
-- status  : ACCEPTED   (prove)
-- author  : @soRaX-dot-curiou5
-- created : 2026-12-14T09:37:09.444286+00:00
-- url     : https://prove2.me/submissions/d307ad8d-5152-42b7-bba2-4140d44e56c6

import Mathlib
set_option maxHeartbeats 400000

open CategoryTheory AlgebraicGeometry TopologicalSpace
open Polynomial

theorem solution : ∀ (L : Type) [Field L] (ψ : ℂ →+* L) (V : ValuationSubring L) (hψ : ∀ a, ψ a ∈ V), (ψ.codRestrict V hψ).EssFiniteType → ∃ s₀ : Finset L, (∀ x ∈ s₀, x ∈ V) ∧ ∀ s ∈ V, ∃ b ∈ Subring.closure (Set.range ψ ∪ ↑s₀), ∃ d ∈ Subring.closure (Set.range ψ ∪ ↑s₀), d ≠ 0 ∧ d⁻¹ ∈ V ∧ s = b / d := by
  classical
  intro L _ ψ V hψ hE
  let _ : Algebra ℂ V := (ψ.codRestrict V hψ).toAlgebra
  have : Algebra.EssFiniteType ℂ V := hE
  obtain ⟨s, hs⟩ := (inferInstance : Algebra.EssFiniteType ℂ V).cond
  refine ⟨s.image (fun x : V => (x : L)), ?_, ?_⟩
  · intro x hx
    simp only [Finset.mem_image] at hx
    obtain ⟨y, _, rfl⟩ := hx
    exact y.2
  · intro x hx
    have hcl : ∀ y : V, y ∈ Algebra.adjoin ℂ (s : Set V) →
        (y : L) ∈ Subring.closure (Set.range ψ ∪ ↑(s.image (fun x : V => (x : L)))) := by
      intro y hy
      induction hy using Algebra.adjoin_induction with
      | mem z hz =>
        refine Subring.subset_closure (Or.inr ?_)
        simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe]
        exact ⟨z, hz, rfl⟩
      | algebraMap c =>
        refine Subring.subset_closure (Or.inl ⟨c, rfl⟩)
      | add u v _ _ hu hv =>
        exact Subring.add_mem _ hu hv
      | mul u v _ _ hu hv =>
        exact Subring.mul_mem _ hu hv
    obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.mk'_surjective
      ((IsUnit.submonoid V).comap (algebraMap (Algebra.adjoin ℂ (s : Set V)) V)) (⟨x, hx⟩ : V)
    have hspec := IsLocalization.mk'_spec V a b
    have hab' : IsLocalization.mk' V a b = (⟨x, hx⟩ : V) := hab
    rw [hab'] at hspec
    have hbu : IsUnit (algebraMap (Algebra.adjoin ℂ (s : Set V)) V (b : Algebra.adjoin ℂ (s : Set V))) := b.2
    have hbu' : IsUnit ((b : Algebra.adjoin ℂ (s : Set V)) : V) := hbu
    have hD0 : (((b : Algebra.adjoin ℂ (s : Set V)) : V) : L) ≠ 0 := by
      intro h
      have : ((b : Algebra.adjoin ℂ (s : Set V)) : V) = 0 := Subtype.ext h
      rw [this] at hbu'
      exact not_isUnit_zero hbu'
    refine ⟨((a : V) : L), hcl _ a.2, (((b : Algebra.adjoin ℂ (s : Set V)) : V) : L),
      hcl _ (b : Algebra.adjoin ℂ (s : Set V)).2, hD0, ?_, ?_⟩
    · obtain ⟨w, hw⟩ := hbu'.exists_left_inv
      have : (w : L) = ((((b : Algebra.adjoin ℂ (s : Set V)) : V) : L))⁻¹ := by
        have h1 : (w : L) * (((b : Algebra.adjoin ℂ (s : Set V)) : V) : L) = 1 := by
          have := congrArg (fun z : V => (z : L)) hw
          simpa using this
        exact eq_inv_of_mul_eq_one_left h1
      rw [← this]; exact w.2
    · have h1 : x * (((b : Algebra.adjoin ℂ (s : Set V)) : V) : L) = ((a : V) : L) := by
        have := congrArg (fun z : V => (z : L)) hspec
        simpa using this
      field_simp
      exact h1
