-- Prove2me | solution 1 for GlobalTheory.HomAlgAny.surjective_of_forall_sub_mem
-- status  : ACCEPTED   (prove)
-- author  : @soRaX-dot-curiou5
-- created : 2026-12-14T07:56:01.412755+00:00
-- url     : https://prove2.me/submissions/70995e4d-10c4-4590-b8d8-ba59d5c81ba2

import Mathlib
set_option maxHeartbeats 400000

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open scoped Matrix
open MeasureTheory

theorem solution : ∀ {g : ℕ} (T : (Fin g → ℂ) →ₗ[ℂ] (Fin g → ℂ)) (Λ : Submodule ℤ (Fin g → ℂ))
    (hΛ : DiscreteTopology Λ) (h : ∀ x, ∃ z, x - T z ∈ Λ), Function.Surjective T := by
  intro g T Λ hΛ h
  by_contra hns
  haveI : DiscreteTopology Λ := hΛ
  haveI : Countable Λ := by
    have : TopologicalSpace.SeparableSpace Λ := inferInstance
    exact (TopologicalSpace.separableSpace_iff_countable).mp this
  let R : Submodule ℝ (Fin g → ℂ) := (LinearMap.range T).restrictScalars ℝ
  have hR : R ≠ ⊤ := by
    intro htop
    apply hns
    rw [← LinearMap.range_eq_top]
    rw [Submodule.restrictScalars_eq_top_iff] at htop
    exact htop
  have h0 : volume (R : Set (Fin g → ℂ)) = 0 := Measure.addHaar_submodule volume R hR
  have hnull : ∀ l : Λ, volume {x : Fin g → ℂ | x - (l : Fin g → ℂ) ∈ (R : Set (Fin g → ℂ))} = 0 := by
    intro l
    have e : {x : Fin g → ℂ | x - (l : Fin g → ℂ) ∈ (R : Set (Fin g → ℂ))}
        = (fun x => x + (-(l : Fin g → ℂ))) ⁻¹' (R : Set (Fin g → ℂ)) := by
      ext x; simp [sub_eq_add_neg]
    rw [e, measure_preimage_add_right]
    exact h0
  have hcover : (Set.univ : Set (Fin g → ℂ)) ⊆
      ⋃ l : Λ, {x : Fin g → ℂ | x - (l : Fin g → ℂ) ∈ (R : Set (Fin g → ℂ))} := by
    intro x _
    obtain ⟨z, hz⟩ := h x
    refine Set.mem_iUnion.mpr ⟨⟨x - T z, hz⟩, ?_⟩
    show x - (x - T z) ∈ (R : Set (Fin g → ℂ))
    have : x - (x - T z) = T z := by abel
    rw [this]
    exact ⟨z, rfl⟩
  have hzero : volume (Set.univ : Set (Fin g → ℂ)) = 0 :=
    measure_mono_null hcover (measure_iUnion_null hnull)
  have hpos : volume (Set.univ : Set (Fin g → ℂ)) ≠ 0 :=
    isOpen_univ.measure_ne_zero _ Set.univ_nonempty
  exact hpos hzero
