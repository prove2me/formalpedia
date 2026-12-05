-- Prove2me | solution 1 for WeilConjectures.Etale.exists_localization_etale_over_kummer
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T07:26:50.887175+00:00
-- url     : https://prove2.me/submissions/b5c6859e-c7c7-4013-ad14-64f3ac4d3c5e

import Mathlib
import Definitions.hex_1e.hex_d6.Def_WeilConjectures_PoincareDuality_AcycLocalOrigin
import Theorems.hex_e5.hex_09.Thm_WeilConjectures_Etale_exists_localization_tensor_paste
import Theorems.hex_96.hex_60.Thm_WeilConjectures_Etale_integralClosure_eq_adjoin_and_etale_kummer
import Theorems.hex_a1.hex_9b.Thm_WeilConjectures_Etale_irreducible_X_pow_sub_C_of_isPrime_span
import Theorems.hex_d9.hex_2d.Thm_WeilConjectures_Etale_isLocalization_integralClosure_localization
import Theorems.hex_9f.hex_86.Thm_WeilConjectures_Etale_isPushout_adjoinRoot_map

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.exists_localization_etale_over_kummer`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false
set_option linter.style.haveILetI false

noncomputable section

open Polynomial IsLocalRing
open scoped TensorProduct
open WeilConjectures.PoincareDuality.AcycLocal

namespace WeilConjectures.Etale

/-- Above a height one prime, the normalized Kummer extension is étale over the root extension -/
theorem _root_.solution
    (A : Type) [CommRing A] [IsDomain A] [IsNoetherianRing A] [IsIntegrallyClosed A]
    [HenselianLocalRing A] (p : Ideal A) [p.IsPrime]
    [IsDiscreteValuationRing (Localization.AtPrime p)] (π : A)
    (hπ : Irreducible (algebraMap A (Localization.AtPrime p) π)) (n : ℕ) (hn0 : n ≠ 0)
    (hn : IsUnit (n : A)) (F F₂ : Type) [Field F] [Algebra A F] [IsFractionRing A F] [Field F₂]
    [Algebra F F₂] [Algebra A F₂] [IsScalarTower A F F₂] {κ : Type} [Finite κ] (a : κ → A)
    (k₀ : κ) (ha₀ : a k₀ = π) (ha : ∀ k, k ≠ k₀ → a k ∉ p) (w : κ → F₂)
    (hw : ∀ k, w k ^ n = algebraMap A F₂ (a k)) (hgen : Algebra.adjoin F (Set.range w) = ⊤)
    (R : Type) [CommRing R] [Algebra (THens A (maximalIdeal A)) R]
    [IsLocalization (p.primeCompl.map (tBase A (maximalIdeal A))) R] :
    letI : Algebra A (THens A (maximalIdeal A)) := (tBase A (maximalIdeal A)).toAlgebra
    ∃ (T : Type) (_ : CommRing T)
      (_ : Algebra (THens A (maximalIdeal A) ⊗[A] integralClosure A F₂) T)
      (_ : Algebra (THens A (maximalIdeal A)) T)
      (_ : IsScalarTower (THens A (maximalIdeal A))
        (THens A (maximalIdeal A) ⊗[A] integralClosure A F₂) T)
      (_ : Algebra R T) (_ : IsScalarTower (THens A (maximalIdeal A)) R T)
      (_ : Algebra (AdjoinRoot (X ^ n - C (algebraMap (THens A (maximalIdeal A)) R
        (tBase A (maximalIdeal A) π)))) T)
      (_ : IsScalarTower R (AdjoinRoot (X ^ n - C (algebraMap (THens A (maximalIdeal A)) R
        (tBase A (maximalIdeal A) π)))) T),
      IsLocalization ((p.primeCompl.map (tBase A (maximalIdeal A))).map
        (algebraMap (THens A (maximalIdeal A))
          (THens A (maximalIdeal A) ⊗[A] integralClosure A F₂))) T ∧
      Algebra.Etale (AdjoinRoot (X ^ n - C (algebraMap (THens A (maximalIdeal A)) R
        (tBase A (maximalIdeal A) π)))) T := by
  classical
  letI : Algebra A (THens A (maximalIdeal A)) := (tBase A (maximalIdeal A)).toAlgebra
  set H := THens A (maximalIdeal A)
  set O := Localization.AtPrime p
  set π' : O := algebraMap A O π
  set ϖ : R := algebraMap H R (tBase A (maximalIdeal A) π)
  set R₁ := AdjoinRoot (X ^ n - C ϖ)

  have hunitF : ∀ s : p.primeCompl, IsUnit (algebraMap A F s) := fun ⟨s, hs⟩ ↦
    isUnit_iff_ne_zero.mpr fun h ↦ hs (by
      have : s = 0 := IsFractionRing.injective A F (h.trans (map_zero _).symm)
      exact this ▸ p.zero_mem)
  letI : Algebra O F := (IsLocalization.lift (M := p.primeCompl) (S := O) hunitF).toAlgebra
  haveI : IsScalarTower A O F := IsScalarTower.of_algebraMap_eq' (IsLocalization.lift_comp hunitF).symm
  haveI : IsFractionRing O F := IsFractionRing.isFractionRing_of_isDomain_of_isLocalization p.primeCompl O F
  letI : Algebra O F₂ := ((algebraMap F F₂).comp (algebraMap O F)).toAlgebra
  haveI : IsScalarTower O F F₂ := IsScalarTower.of_algebraMap_eq' rfl
  haveI : IsScalarTower A O F₂ := IsScalarTower.of_algebraMap_eq fun x ↦ by
    rw [IsScalarTower.algebraMap_apply A F F₂, IsScalarTower.algebraMap_apply A O F]
    rfl

  have hunitO : ∀ k, k ≠ k₀ → IsUnit (algebraMap A O (a k)) := fun k hk ↦
    (IsLocalization.AtPrime.isUnit_to_map_iff O p (a k)).mpr (ha k hk)
  obtain ⟨hdvrB, hO₂eq, hO₂fin, hO₂et⟩ := integralClosure_eq_adjoin_and_etale_kummer O π' hπ n hn0
    (by simpa using hn.map (algebraMap A O)) (fun k ↦ algebraMap A O (a k)) k₀ (by rw [ha₀])
    hunitO F F₂ w (fun k ↦ by rw [hw k, IsScalarTower.algebraMap_apply A O F₂]) hgen
  set B' := Algebra.adjoin O {w k₀}
  set O₂' := Algebra.adjoin B' (Set.range w)
  haveI := hO₂et

  have hunitR : ∀ s : p.primeCompl,
      IsUnit (((algebraMap H R).comp (tBase A (maximalIdeal A))) s) :=
    fun ⟨s, hs⟩ ↦ IsLocalization.map_units R (⟨tBase A (maximalIdeal A) s, s, hs, rfl⟩ :
      p.primeCompl.map (tBase A (maximalIdeal A)))
  letI : Algebra O R := (IsLocalization.lift (M := p.primeCompl) (S := O) hunitR).toAlgebra
  have hOR : ∀ x : A, algebraMap O R (algebraMap A O x) = algebraMap H R (tBase A (maximalIdeal A) x) :=
    fun x ↦ IsLocalization.lift_eq hunitR x

  haveI : FaithfulSMul O F₂ := by
    rw [faithfulSMul_iff_algebraMap_injective, IsScalarTower.algebraMap_eq O F F₂]
    exact (algebraMap F F₂).injective.comp (IsFractionRing.injective O F)
  haveI : Module.IsTorsionFree O F₂ := Module.isTorsionFree_iff_faithfulSMul.mpr inferInstance
  have hn0' : 0 < n := Nat.pos_of_ne_zero hn0
  have hπ0 : π' ≠ 0 := hπ.ne_zero
  have hroot : Polynomial.aeval (w k₀) (X ^ n - C π') = 0 := by
    rw [map_sub, map_pow, aeval_X, aeval_C, hw k₀, ha₀, IsScalarTower.algebraMap_apply A O F₂,
      sub_self]
  have hint : IsIntegral O (w k₀) := ⟨X ^ n - C π', monic_X_pow_sub_C π' hn0, by
    rw [← Polynomial.aeval_def]; exact hroot⟩
  have hirr : Irreducible (X ^ n - C π' : O[X]) :=
    irreducible_X_pow_sub_C_of_isPrime_span π' n hn0'
      ((Ideal.span_singleton_prime hπ0).mpr hπ.prime) hπ0
  have hmin : minpoly O (w k₀) = X ^ n - C π' := by
    have hdvd := minpoly.isIntegrallyClosed_dvd hint hroot
    exact (Polynomial.eq_of_monic_of_associated (minpoly.monic hint) (monic_X_pow_sub_C π' hn0)
      ((Irreducible.associated_of_dvd (minpoly.irreducible hint) hirr hdvd))).symm.symm

  set B'' := AdjoinRoot (minpoly O (w k₀))
  have hq : (minpoly O (w k₀)).map (algebraMap O R) = X ^ n - C ϖ := by
    rw [hmin, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C, hOR]
  obtain ⟨_, P3⟩ := isPushout_adjoinRoot_map O R (minpoly O (w k₀)) (X ^ n - C ϖ) hq
  letI : Algebra B'' R₁ :=
    (AdjoinRoot.map (algebraMap O R) (minpoly O (w k₀)) (X ^ n - C ϖ) (hq ▸ dvd_rfl)).toAlgebra

  let e₀ : B'' ≃ₐ[O] B' := minpoly.equivAdjoin hint
  set O₂ := integralClosure O F₂
  let e₂ : O₂' ≃+* O₂ := (Subalgebra.equivOfEq _ _ hO₂eq).toRingEquiv
  letI : Algebra B'' B' := e₀.toRingEquiv.toRingHom.toAlgebra
  letI : Algebra B'' O₂' := ((algebraMap B' O₂').comp (algebraMap B'' B')).toAlgebra
  haveI : IsScalarTower B'' B' O₂' := IsScalarTower.of_algebraMap_eq' rfl
  let e₁ : B'' ≃ₐ[B''] B' := { e₀.toRingEquiv with commutes' := fun _ ↦ rfl }
  haveI : Algebra.Etale B'' B' := Algebra.Etale.of_equiv e₁
  haveI : Algebra.Etale B'' O₂' := Algebra.Etale.comp B'' B' O₂'
  letI : Algebra B'' O₂ := (e₂.toRingHom.comp (algebraMap B'' O₂')).toAlgebra
  haveI : Algebra.Etale B'' O₂ :=
    Algebra.Etale.of_equiv (R := B'') (A := O₂') (B := O₂)
      (AlgEquiv.ofRingEquiv (R := B'') (A₁ := O₂') (A₂ := O₂) (f := e₂) fun _ ↦ rfl)
  haveI : IsScalarTower O B'' O₂ := IsScalarTower.of_algebraMap_eq fun x ↦ Subtype.ext (by
    change algebraMap O F₂ x = ((algebraMap B'' B' (algebraMap O B'' x) : B') : F₂)
    rw [show algebraMap B'' B' (algebraMap O B'' x) = algebraMap O B' x from e₀.commutes x]
    rfl)

  set A₂ := integralClosure A F₂
  haveI : IsLocalization (Algebra.algebraMapSubmonoid F₂ p.primeCompl) F₂ :=
    IsLocalization.of_le_isUnit (by
      rintro _ ⟨s, hs, rfl⟩
      refine isUnit_iff_ne_zero.mpr fun h ↦ hs ?_
      have h' : algebraMap A F₂ s = algebraMap A F₂ 0 := h.trans (map_zero _).symm
      rw [IsScalarTower.algebraMap_apply A F F₂, IsScalarTower.algebraMap_apply A F F₂] at h'
      have := IsFractionRing.injective A F ((algebraMap F F₂).injective h')
      exact this ▸ p.zero_mem)
  letI : Algebra A₂ O₂ :=
    (integralClosureLocalizationMap_ofLocalization (R := A) (Y := F₂) (Rₘ := O) (Yₘ := F₂)).toAlgebra
  have hloc2 : IsLocalization (Algebra.algebraMapSubmonoid A₂ p.primeCompl) O₂ :=
    isLocalization_integralClosure_localization (Rₘ := O) (Yₘ := F₂) p.primeCompl
  haveI : IsScalarTower A A₂ O₂ := IsScalarTower.of_algebraMap_eq fun x ↦ Subtype.ext rfl
  have P2 : Algebra.IsPushout A O A₂ O₂ :=
    ((Algebra.isLocalization_iff_isPushout (R := A) p.primeCompl (A := O) (T := A₂)
      (B := O₂)).mp hloc2).symm
  haveI : IsLocalization (p.primeCompl.map (algebraMap A H)) R := ‹_›
  letI : Algebra A R := ((algebraMap H R).comp (algebraMap A H)).toAlgebra
  haveI : IsScalarTower A H R := IsScalarTower.of_algebraMap_eq' rfl
  haveI : IsScalarTower A O R := IsScalarTower.of_algebraMap_eq fun x ↦ (hOR x).symm
  obtain ⟨T, i1, i2, i3, i4, i5, i6, i7, i8, hloc, het⟩ :=
    exists_localization_tensor_paste A H O R A₂ O₂ B'' R₁ p.primeCompl
  exact ⟨T, i1, i2, i3, i4, i5, i6, i7, i8, hloc, het⟩

end WeilConjectures.Etale
end

end
