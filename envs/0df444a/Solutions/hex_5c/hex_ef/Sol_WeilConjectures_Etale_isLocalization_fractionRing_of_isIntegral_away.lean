-- Prove2me | solution 1 for WeilConjectures.Etale.isLocalization_fractionRing_of_isIntegral_away
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:21:54.625394+00:00
-- url     : https://prove2.me/submissions/cc6fc203-3d89-44ca-9681-e8e81c10ca13

import Mathlib

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.isLocalization_fractionRing_of_isIntegral_away`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

namespace WeilConjectures.Etale

/-- The fraction field of an integral extension of a localization at a discrete valuation -/
theorem _root_.solution
    {C Cπ E L : Type*} [CommRing C] [IsDomain C] (π : C) [CommRing Cπ] [Algebra C Cπ]
    [IsLocalization.Away π Cπ] [CommRing E] [IsDomain E] [Algebra C E] [Algebra Cπ E]
    [IsScalarTower C Cπ E] [Algebra.IsIntegral Cπ E]
    (hinj : Function.Injective (algebraMap Cπ E)) [Field L] [Algebra E L] [IsFractionRing E L]
    (𝔭 : Ideal C) [𝔭.IsPrime] [IsDiscreteValuationRing (Localization.AtPrime 𝔭)]
    (hπ : Irreducible (algebraMap C (Localization.AtPrime 𝔭) π)) :
    IsLocalization (Algebra.algebraMapSubmonoid E 𝔭.primeCompl) L := by
  have hπ0 : π ≠ 0 := fun h => hπ.ne_zero (by rw [h, map_zero])
  have hCinj : Function.Injective (algebraMap C E) := by
    rw [IsScalarTower.algebraMap_eq C Cπ E]
    exact hinj.comp (IsLocalization.injective Cπ (powers_le_nonZeroDivisors_of_noZeroDivisors hπ0))
  have hπE : IsUnit (algebraMap C E π) := by
    rw [IsScalarTower.algebraMap_apply C Cπ E]
    exact (IsLocalization.Away.algebraMap_isUnit π).map _

  have : Nontrivial Cπ := (algebraMap Cπ E).domain_nontrivial
  have hdiv : ∀ b : E, b ≠ 0 → ∃ b' : E, ∃ s ∈ 𝔭.primeCompl, b * b' = algebraMap C E s := by
    intro b hb
    have hne := Ideal.comap_ne_bot_of_integral_mem (R := Cπ) hb (Ideal.mem_span_singleton_self b)
      (Algebra.IsIntegral.isIntegral b)
    obtain ⟨r, hr, hr0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    rw [Ideal.mem_comap, Ideal.mem_span_singleton'] at hr
    obtain ⟨b₁, hb₁⟩ := hr
    obtain ⟨⟨a, ⟨_, k, rfl⟩⟩, hak⟩ := IsLocalization.surj (Submonoid.powers π) r
    simp only at hak
    have ha0 : a ≠ 0 := by
      rintro rfl
      rw [map_zero] at hak
      exact hr0 ((IsLocalization.Away.algebraMap_isUnit π).pow k |>.mul_left_eq_zero.1
        (by rw [← map_pow]; exact hak))
    have haA : algebraMap C (Localization.AtPrime 𝔭) a ≠ 0 := fun h =>
      ha0 (IsLocalization.injective (Localization.AtPrime 𝔭) 𝔭.primeCompl_le_nonZeroDivisors
        (by rw [h, map_zero]))
    obtain ⟨m, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible haA hπ
    obtain ⟨⟨t, s⟩, hts⟩ := IsLocalization.mk'_surjective 𝔭.primeCompl (u : Localization.AtPrime 𝔭)
    simp only [Function.uncurry_apply_pair] at hts
    have ht : t ∈ 𝔭.primeCompl := by
      rw [← IsLocalization.AtPrime.isUnit_to_map_iff (Localization.AtPrime 𝔭) 𝔭]
      have : algebraMap C (Localization.AtPrime 𝔭) t =
          (u : Localization.AtPrime 𝔭) * algebraMap C _ s := by
        rw [← hts, IsLocalization.mk'_spec]
      rw [this]; exact u.isUnit.mul (IsLocalization.map_units _ s)
    have heq : algebraMap C (Localization.AtPrime 𝔭) (a * s) =
        algebraMap C (Localization.AtPrime 𝔭) (t * π ^ m) := by
      rw [map_mul, map_mul, map_pow, hu, ← hts, mul_comm (IsLocalization.mk' _ t s), mul_assoc,
        IsLocalization.mk'_spec, mul_comm]
    obtain ⟨c, hc⟩ := (IsLocalization.eq_iff_exists 𝔭.primeCompl (Localization.AtPrime 𝔭)).1 heq

    have hE : algebraMap C E a = b₁ * b * algebraMap C E (π ^ k) := by
      rw [IsScalarTower.algebraMap_apply C Cπ E, ← hak, map_mul, hb₁,
        ← IsScalarTower.algebraMap_apply]
    obtain ⟨v, hv⟩ := hπE.pow m
    refine ⟨b₁ * algebraMap C E (π ^ k) * algebraMap C E (c * s) * ↑v⁻¹, c * t,
      𝔭.primeCompl.mul_mem c.2 ht, ?_⟩
    have hc' : algebraMap C E (c * (a * s)) = algebraMap C E (c * (t * π ^ m)) := congrArg _ hc
    rw [map_mul, map_mul, hE, map_mul, map_mul, map_pow (algebraMap C E) π m, ← hv] at hc'
    rw [map_mul, ← map_mul]
    calc b * (b₁ * algebraMap C E (π ^ k) * algebraMap C E (c * s) * ↑v⁻¹)
        = (algebraMap C E ↑c * (b₁ * b * algebraMap C E (π ^ k) * algebraMap C E s)) * ↑v⁻¹ := by
          rw [map_mul]; ring
      _ = algebraMap C E ↑c * (algebraMap C E t * ↑v) * ↑v⁻¹ := by rw [hc']
      _ = algebraMap C E (↑c * t) := by rw [map_mul, mul_assoc, mul_assoc, Units.mul_inv, mul_one]
  have hEL : Function.Injective (algebraMap E L) := IsFractionRing.injective E L
  refine ⟨?_, fun z => ?_, fun {x y} hxy => ⟨1, ?_⟩⟩
  · rintro ⟨_, s, hs, rfl⟩
    refine IsUnit.mk0 _ ?_
    rw [map_ne_zero_iff _ hEL, map_ne_zero_iff _ hCinj]
    exact fun h => hs (h ▸ 𝔭.zero_mem)
  · obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := E) z
    have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
    obtain ⟨b', s, hs, hbs⟩ := hdiv b hb0
    refine ⟨⟨a * b', ⟨algebraMap C E s, s, hs, rfl⟩⟩, ?_⟩
    simp only
    rw [← hbs, map_mul, map_mul, div_mul_eq_mul_div, mul_div_assoc, mul_div_cancel_left₀ _
      ((map_ne_zero_iff _ hEL).2 hb0)]
  · simp only [OneMemClass.coe_one, one_mul]; exact hEL hxy

end WeilConjectures.Etale

end
