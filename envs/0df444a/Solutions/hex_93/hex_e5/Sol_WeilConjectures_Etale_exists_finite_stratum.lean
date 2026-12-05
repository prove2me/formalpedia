-- Prove2me | solution 1 for WeilConjectures.Etale.exists_finite_stratum
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:21:12.377288+00:00
-- url     : https://prove2.me/submissions/1659bb74-fa74-4e58-aaa9-153707b7de6e

import Mathlib
import Theorems.hex_ea.hex_94.Thm_WeilConjectures_Etale_exists_isFinite_pullback_away

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.exists_finite_stratum`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Topology

namespace WeilConjectures.Etale

universe u

set_option backward.isDefEq.respectTransparency.types false

variable {U X : Scheme.{u}} (j : U ⟶ X)

variable [Etale j] [IsSeparated j] [QuasiCompact j]

set_option backward.isDefEq.respectTransparency false in

/-- A nonempty closed set contains a locally closed stratum over which an étale map is finite -/
theorem _root_.solution [IsLocallyNoetherian X] (Z : TopologicalSpace.Closeds X)
    (hZ : (Z : Set X).Nonempty) :
    ∃ (T : Scheme.{u}) (t : T ⟶ X), IsImmersion t ∧ IsFinite (pullback.snd j t) ∧
      (Set.range t).Nonempty ∧ Set.range t ⊆ Z ∧ IsClosed ((Z : Set X) \ Set.range t) := by

  let I := Scheme.IdealSheafData.vanishingIdeal Z
  let ιZ : I.subscheme ⟶ X := I.subschemeι
  have hrange : Set.range ιZ = Z := by
    rw [Scheme.IdealSheafData.range_subschemeι, Scheme.IdealSheafData.coe_support_vanishingIdeal]
  have : IsLocallyNoetherian I.subscheme := LocallyOfFiniteType.isLocallyNoetherian ιZ
  obtain ⟨x, hx⟩ := hZ
  rw [← hrange] at hx
  obtain ⟨z, rfl⟩ := hx

  let 𝒱 := I.subscheme.affineOpenCover
  let i := 𝒱.idx z
  obtain ⟨a, ha⟩ := 𝒱.covers z
  have : IsLocallyNoetherian (Spec (𝒱.X i)) := isLocallyNoetherian_of_isOpenImmersion (𝒱.f i)
  have : IsNoetherianRing (𝒱.X i) := isLocallyNoetherian_Spec.mp inferInstance
  obtain ⟨p, hp, -⟩ := Ideal.exists_minimalPrimes_le (bot_le (a := a.asIdeal))
  have : p.IsPrime := hp.1.1

  let g : Spec (𝒱.X i) ⟶ X := 𝒱.f i ≫ ιZ
  obtain ⟨s, hsp, hfin⟩ := exists_isFinite_pullback_away p hp (pullback.snd j g)
  let ψ := Spec.map (CommRingCat.ofHom (algebraMap (𝒱.X i) (Localization.Away s)))
  refine ⟨Spec (.of (Localization.Away s)), ψ ≫ g, inferInstance, ?_, ?_, ?_, ?_⟩
  · have e : pullback.snd j (ψ ≫ g) =
        (pullbackLeftPullbackSndIso j g ψ).inv ≫ pullback.snd (pullback.snd j g) ψ := by
      rw [Iso.eq_inv_comp, pullbackLeftPullbackSndIso_hom_snd]
    rw [e]
    infer_instance
  ·
    have hpr : (⟨p, ‹_›⟩ : PrimeSpectrum (𝒱.X i)) ∈ Set.range ψ := by
      change _ ∈ Set.range (PrimeSpectrum.comap (algebraMap (𝒱.X i) (Localization.Away s)))
      rw [PrimeSpectrum.localization_away_comap_range (Localization.Away s) s]
      exact hsp
    obtain ⟨w, hw⟩ := hpr
    exact ⟨(ψ ≫ g) w, w, rfl⟩
  · rintro _ ⟨w, rfl⟩
    rw [← hrange]
    exact ⟨(ψ ≫ 𝒱.f i) w, by simp [g, ιZ]⟩
  ·
    let O := Set.range (ψ ≫ 𝒱.f i)
    have hO : IsOpen O := (ψ ≫ 𝒱.f i).isOpenEmbedding.isOpen_range
    have e : (Z : Set X) \ Set.range (ψ ≫ g) = ιZ '' Oᶜ := by
      ext y
      constructor
      · rintro ⟨hyZ, hyt⟩
        rw [← hrange] at hyZ
        obtain ⟨y', rfl⟩ := hyZ
        refine ⟨y', fun hy' ↦ hyt ?_, rfl⟩
        obtain ⟨w, hw⟩ := hy'
        exact ⟨w, by simp only [g, Scheme.Hom.comp_apply] at hw ⊢; rw [hw]⟩
      · rintro ⟨y', hy', rfl⟩
        refine ⟨by rw [← hrange]; exact ⟨y', rfl⟩, ?_⟩
        rintro ⟨w, hw⟩
        apply hy'
        refine ⟨w, ιZ.isClosedEmbedding.injective ?_⟩
        simp only [g, Scheme.Hom.comp_apply] at hw ⊢
        exact hw
    rw [e]
    exact ιZ.isClosedEmbedding.isClosedMap _ hO.isClosed_compl

end WeilConjectures.Etale
end

end
