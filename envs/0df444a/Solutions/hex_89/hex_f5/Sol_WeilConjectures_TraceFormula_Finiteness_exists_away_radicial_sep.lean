-- Prove2me | solution 1 for WeilConjectures.TraceFormula.Finiteness.exists_away_radicial_sep
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-11-30T14:52:02.868038+00:00
-- url     : https://prove2.me/submissions/9c2c51e9-b92f-4337-8df8-c03920a33723

import Mathlib
import Definitions.hex_45.hex_d5.Def_WeilConjectures_TraceFormula_FinitenessStratSep

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.TraceFormula.Finiteness.exists_away_radicial_sep`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open Polynomial

namespace WeilConjectures.TraceFormula.Finiteness

universe u

/-- Generic splitting of a polynomial over a domain into a radicial extension and a separable part -/
theorem _root_.solution {A : Type u} [CommRing A] [IsDomain A] {f₀ : A[X]}
    (hf₀ : f₀ ≠ 0) :
    ∃ (a : A) (_ : a ≠ 0) (B : Type u) (_ : CommRing B) (_ : IsDomain B)
      (_ : Algebra (Localization.Away a) B),
      Module.Finite (Localization.Away a) B ∧
      Function.Injective (algebraMap (Localization.Away a) B) ∧
      (∀ b : B, ∃ n : ℕ, b ^ (ringExpChar A) ^ n ∈ (algebraMap (Localization.Away a) B).range) ∧
      ∃ g : B[X], g.Monic ∧ IsCoprime g (derivative g) ∧ ∃ N : ℕ, g ^ N ∈ Ideal.span
        {f₀.map ((algebraMap (Localization.Away a) B).comp (algebraMap A (Localization.Away a)))} := by
  classical
  set K := FractionRing A
  set e := ringExpChar A
  have : ExpChar K e := expChar_of_injective_algebraMap (IsFractionRing.injective A K) e
  let L := AlgebraicClosure K
  have : ExpChar L e := expChar_of_injective_algebraMap (algebraMap K L).injective e
  let M := perfectClosure K L
  have : ExpChar M e := expChar_of_injective_algebraMap (algebraMap K M).injective e
  have hpow : ∀ x : M, ∃ (n : ℕ) (k : K), x ^ e ^ n = algebraMap K M k := by
    intro x
    obtain ⟨n, k, hk⟩ := (mem_perfectClosure_iff_pow_mem e).mp x.2
    exact ⟨n, k, Subtype.ext (by rw [SubmonoidClass.coe_pow]; exact hk.symm)⟩
  choose nx kx hkx using hpow

  let τ₀ : A →+* M := (algebraMap K M).comp (algebraMap A K)
  have hτ₀ : Function.Injective τ₀ :=
    (algebraMap K M).injective.comp (IsFractionRing.injective A K)
  have hfM : f₀.map τ₀ ≠ 0 := (Polynomial.map_ne_zero_iff hτ₀).mpr hf₀
  obtain ⟨g, hg, ⟨u, v, huv⟩, n, h, hh⟩ := exists_sep_radical hfM
  let S : Finset M := g.coeffs ∪ u.coeffs ∪ v.coeffs ∪ h.coeffs
  obtain ⟨a, ha, hT⟩ := exists_away_mem_range (S.image kx)
  set R := Localization.Away a
  let τ : R →+* M := (algebraMap K M).comp (awayFrac a ha)
  have hτ : Function.Injective τ := (algebraMap K M).injective.comp (awayFrac_injective a ha)
  let _ : Algebra R M := τ.toAlgebra
  have hτA : τ.comp (algebraMap A R) = τ₀ := by
    rw [RingHom.comp_assoc, awayFrac_comp]
  have hSpow : ∀ s ∈ S, ∃ r : R, s ^ e ^ nx s = algebraMap R M r := by
    intro s hs
    obtain ⟨r, hr⟩ := hT (kx s) (Finset.mem_image_of_mem kx hs)
    exact ⟨r, by rw [hkx]; change _ = algebraMap K M (awayFrac a ha r); rw [hr]⟩
  let B : Subalgebra R M := Algebra.adjoin R (S : Set M)
  have he : 0 < e := expChar_pos A e
  have hint : ∀ s ∈ (S : Set M), IsIntegral R s := by
    intro s hs
    obtain ⟨r, hr⟩ := hSpow s hs
    refine ⟨X ^ (e ^ nx s) - C r, monic_X_pow_sub_C r (pow_pos he _).ne', ?_⟩
    rw [eval₂_sub, eval₂_X_pow, eval₂_C, hr, sub_self]
  have hfin : Module.Finite R B :=
    Algebra.finite_adjoin_of_finite_of_isIntegral S.finite_toSet hint
  have hinj : Function.Injective (algebraMap R B) := by
    intro x y hxy
    apply hτ
    have := congrArg Subtype.val hxy
    exact this
  have hrad : B ≤ Subalgebra.perfectClosure R M e := by
    rw [Algebra.adjoin_le_iff]
    intro s hs
    obtain ⟨r, hr⟩ := hSpow s hs
    exact ⟨nx s, r, hr.symm⟩
  have hradB : ∀ b : B, ∃ n : ℕ, b ^ e ^ n ∈ (algebraMap R B).range := by
    intro b
    obtain ⟨m, r, hr⟩ := hrad b.2
    exact ⟨m, r, Subtype.ext (by rw [SubmonoidClass.coe_pow]; exact hr)⟩

  let ψ : B →+* M := B.val.toRingHom
  have hψ : Function.Injective ψ := Subtype.val_injective
  have hSψ : (S : Set M) ⊆ Set.range ψ :=
    fun s hs ↦ ⟨⟨s, Algebra.subset_adjoin hs⟩, rfl⟩
  have hmap : (f₀.map ((algebraMap R B).comp (algebraMap A R))).map ψ = f₀.map τ₀ := by
    rw [Polynomial.map_map, ← hτA]
    rfl
  rw [← hmap] at hh
  obtain ⟨gR, h1, h2, h3⟩ := exists_lift_sep ψ hψ hg huv hh
    (coeff_mem_range_of_subset _ (by intro x hx; simp_all [S]) hSψ)
    (coeff_mem_range_of_subset _ (by intro x hx; simp_all [S]) hSψ)
    (coeff_mem_range_of_subset _ (by intro x hx; simp_all [S]) hSψ)
    (coeff_mem_range_of_subset _ (by intro x hx; simp_all [S]) hSψ)
  exact ⟨a, ha, B, inferInstance, inferInstance, inferInstance, hfin, hinj, hradB, gR, h1, h2, n, h3⟩

end WeilConjectures.TraceFormula.Finiteness
end

end
