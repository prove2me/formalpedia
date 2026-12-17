-- Prove2me | solution 1 for GlobalTheory.KeyUnitGood.exists_unit_of_map
-- status  : ACCEPTED   (prove)
-- author  : @soRaX-dot-curiou5
-- created : 2026-12-14T08:53:23.144131+00:00
-- url     : https://prove2.me/submissions/c646b466-ff05-4d27-83dc-87396542aab2

import Mathlib
set_option maxHeartbeats 400000

open AlgebraicGeometry CategoryTheory Limits NumberField
open scoped LaurentSeries

theorem solution {R K A B : Type} [CommRing R] [IsDomain R] [ValuationRing R] [Field K] [Algebra R K]
    [IsFractionRing R K] [CommRing A] [Field B] [Algebra A B] [IsFractionRing A B] (e : R →+* A)
    [IsLocalHom e] (la : K →+* B) (hla : ∀ r, la (algebraMap R K r) = algebraMap A B (e r)) (x : K) (u : Aˣ)
    (hx : la x = algebraMap A B u) : ∃ v : Rˣ, x = algebraMap R K v := by
  have hu : IsUnit (algebraMap A B (u : A)) := u.isUnit.map (algebraMap A B)
  have hx0 : x ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hx
    exact hu.ne_zero hx.symm
  have hinj : Function.Injective (algebraMap A B) := IsFractionRing.injective A B
  rcases ValuationRing.isInteger_or_isInteger R x with ⟨a, ha⟩ | ⟨a, ha⟩
  · -- x = algebraMap a
    have h1 : e a = (u : A) := by
      apply hinj
      rw [← hla, ha, hx]
    have : IsUnit a := isUnit_of_map_unit e a (h1 ▸ u.isUnit)
    obtain ⟨v, rfl⟩ := this
    exact ⟨v, ha.symm⟩
  · -- x⁻¹ = algebraMap a
    have hinv : la x⁻¹ = algebraMap A B ((u⁻¹ : Aˣ) : A) := by
      rw [map_inv₀, hx]
      simp [map_units_inv]
    have h1 : e a = ((u⁻¹ : Aˣ) : A) := by
      apply hinj
      rw [← hla, ha, hinv]
    have : IsUnit a := isUnit_of_map_unit e a (h1 ▸ (u⁻¹).isUnit)
    obtain ⟨v, rfl⟩ := this
    refine ⟨v⁻¹, ?_⟩
    have : x⁻¹ = algebraMap R K v := ha.symm
    rw [map_units_inv, ← this, inv_inv]

