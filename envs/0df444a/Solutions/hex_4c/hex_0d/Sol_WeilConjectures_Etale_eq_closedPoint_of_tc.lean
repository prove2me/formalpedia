-- Prove2me | solution 1 for WeilConjectures.Etale.eq_closedPoint_of_tc
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T07:26:48.584564+00:00
-- url     : https://prove2.me/submissions/0e811dd1-5544-47fa-98a7-daf8b8ac6312

import Mathlib
import Definitions.hex_35.hex_f2.Def_WeilConjectures_HigherDirectImage_SpOSh

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.eq_closedPoint_of_tc`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry WeilConjectures.Etale WeilConjectures.Etale.ShStalk
open WeilConjectures.HigherDirectImage.Sp

open WeilConjectures WeilConjectures.Etale in

/-- Only the closed point of the strict henselization lies over the base point -/
theorem _root_.solution {B : Type} [CommRing B] {Ω : Type} [Field Ω]
    [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ Spec (.of B)) (x : Spec (OSh s)) (hx : tc s x = s default) :
    x = IsLocalRing.closedPoint (OSh s) := by
  apply PrimeSpectrum.ext
  refine le_antisymm (IsLocalRing.le_maximalIdeal x.isPrime.ne_top) ?_
  intro f hf
  have hf0 : shToΩ s f = 0 := (mem_maximalIdeal_iff s f).1 hf
  obtain ⟨R, g, hg, ψ, h, r, rfl⟩ := exists_ιR s f

  let y : Spec R := sigR s R g ψ h x
  let q₀ : Spec R := Spec.map ψ default
  have hgy : g y = g q₀ := by
    change (sigR s R g ψ h ≫ g) x = (Spec.map ψ ≫ g) default
    rw [sigR_tc, h, hx]
  have hr0 : ψ r = 0 := by rwa [← CommRingCat.comp_apply, ιR_shToΩ] at hf0
  have hy : ∀ t : R, t ∈ y.asIdeal ↔ ιR s R g ψ h t ∈ x.asIdeal := by
    intro t
    change t ∈ (Spec.map (ιR s R g ψ h) x).asIdeal ↔ _
    rw [Spec.map_apply]
    exact Iff.rfl
  have hq₀ : ∀ t : R, t ∈ q₀.asIdeal ↔ ψ t = 0 := by
    intro t
    change t ∈ (Spec.map ψ default).asIdeal ↔ _
    rw [Spec.map_apply]
    change ψ t ∈ PrimeSpectrum.asIdeal (default : Spec (CommRingCat.of Ω)) ↔ _
    have hbot : PrimeSpectrum.asIdeal (default : Spec (CommRingCat.of Ω)) = ⊥ :=
      @Ideal.eq_bot_of_prime _ _ _ (default : Spec (CommRingCat.of Ω)).isPrime
    rw [hbot, Ideal.mem_bot]
  by_cases hle : y.asIdeal ≤ q₀.asIdeal
  ·
    let φg := Spec.preimage g
    have hgφ : Spec.map φg = g := Spec.map_preimage g
    let _ : Algebra B R := φg.hom.toAlgebra
    have hφ : φg.hom.Etale := by
      have : AlgebraicGeometry.Etale (Spec.map φg) := hgφ ▸ hg
      exact (HasRingHomProperty.Spec_iff (P := @AlgebraicGeometry.Etale)).1 this
    have : Algebra.Etale B R := RingHom.etale_algebraMap.1 hφ
    have hund : y.asIdeal.under B = q₀.asIdeal.under B := by
      have := congrArg PrimeSpectrum.asIdeal hgy
      rw [← hgφ, Spec.map_apply, Spec.map_apply] at this
      exact this
    have := y.isPrime
    have := q₀.isPrime
    have heq := Algebra.QuasiFinite.eq_of_le_of_under_eq (R := B) y.asIdeal q₀.asIdeal hle hund
    exact (hy r).1 (heq ▸ (hq₀ r).2 hr0)
  · obtain ⟨t, ht, ht0⟩ := Set.not_subset.1 hle
    have hψt : ψ t ≠ 0 := fun h0 ↦ ht0 ((hq₀ t).2 h0)
    have hu : IsUnit (ιR s R g ψ h t) := by
      apply isUnit_of_shToΩ_ne_zero
      rwa [← CommRingCat.comp_apply, ιR_shToΩ]
    exact absurd (Ideal.eq_top_of_isUnit_mem _ ((hy t).1 ht) hu) x.isPrime.ne_top

end
