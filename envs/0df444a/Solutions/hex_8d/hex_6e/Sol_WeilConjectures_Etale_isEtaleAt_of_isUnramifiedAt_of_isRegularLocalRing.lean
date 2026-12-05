-- Prove2me | solution 1 for WeilConjectures.Etale.isEtaleAt_of_isUnramifiedAt_of_isRegularLocalRing
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:55:16.634715+00:00
-- url     : https://prove2.me/submissions/e6e006d5-6623-4856-8dca-d8bda66b9617

import Mathlib
import Theorems.hex_52.hex_17.Thm_Algebra_etale_of_isRegularLocalRing_of_ringKrullDim_eq_two

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.isEtaleAt_of_isUnramifiedAt_of_isRegularLocalRing`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

universe u

namespace WeilConjectures.Etale

/-- Purity: unramified in codimension one over a regular local ring of dimension two gives étale -/
theorem _root_.solution
    {R B : Type u} [CommRing R] [IsDomain R] [CommRing B] [Algebra R B]
    [Module.Finite R B] [Module.IsTorsionFree R B]
    (hnorm : ∀ (Q : Ideal B) [Q.IsPrime],
      IsDomain (Localization.AtPrime Q) ∧ IsIntegrallyClosed (Localization.AtPrime Q))
    (m : Ideal R) [m.IsMaximal] [IsRegularLocalRing (Localization.AtPrime m)]
    (hdim : ringKrullDim (Localization.AtPrime m) = 2)
    (hunr : ∀ (Q : Ideal B) [Q.IsPrime], Q.comap (algebraMap R B) ≤ m →
      Q.comap (algebraMap R B) ≠ m → Algebra.IsUnramifiedAt R Q)
    (Q : Ideal B) [Q.IsPrime] (hQ : Q.comap (algebraMap R B) = m) : Algebra.IsEtaleAt R Q := by
  let Rm := Localization.AtPrime m
  let M := Algebra.algebraMapSubmonoid B m.primeCompl
  let Bm := Localization M

  have key : ∀ (Q' : Ideal Bm) [Q'.IsPrime],
      Localization.AtPrime (Q'.comap (algebraMap B Bm)) ≃ₐ[B] Localization.AtPrime Q' :=
    fun Q' _ => IsLocalization.algEquiv (Q'.comap (algebraMap B Bm)).primeCompl _ _
  have hfin : Module.Finite Rm Bm := Module.Finite.of_isLocalization R B m.primeCompl
  have htf : Module.IsTorsionFree Rm Bm := by
    have : IsLocalizedModule m.primeCompl (IsScalarTower.toAlgHom R B Bm).toLinearMap :=
      isLocalizedModule_iff_isLocalization.2 inferInstance
    exact IsLocalizedModule.isTorsionFree (IsScalarTower.toAlgHom R B Bm).toLinearMap m.primeCompl
  have hB : ∀ (Q' : Ideal Bm) [Q'.IsMaximal],
      IsDomain (Localization.AtPrime Q') ∧ IsIntegrallyClosed (Localization.AtPrime Q') := by
    intro Q' _
    obtain ⟨hd, hic⟩ := hnorm (Q'.comap (algebraMap B Bm))
    let φ := (key Q').toRingEquiv
    exact ⟨Function.Injective.isDomain (φ.symm.toRingHom) (by exact φ.symm.injective),
      IsIntegrallyClosed.of_equiv φ⟩
  have hunr' : ∀ (Q' : Ideal Bm) [Q'.IsPrime],
      Q'.comap (algebraMap Rm Bm) ≠ IsLocalRing.maximalIdeal Rm → Algebra.IsUnramifiedAt Rm Q' := by
    intro Q' _ hne
    set P := Q'.comap (algebraMap B Bm)
    have hPR : P.comap (algebraMap R B) = (Q'.comap (algebraMap Rm Bm)).comap (algebraMap R Rm) := by
      simp only [P, Ideal.comap_comap, ← IsScalarTower.algebraMap_eq]
    have hle : P.comap (algebraMap R B) ≤ m := by
      intro x hx
      by_contra hxm
      rw [hPR, Ideal.mem_comap] at hx
      exact (Ideal.IsPrime.ne_top inferInstance)
        (Ideal.eq_top_of_isUnit_mem _ hx (IsLocalization.map_units Rm ⟨x, show x ∈ m.primeCompl from hxm⟩))
    have hne' : P.comap (algebraMap R B) ≠ m := by
      intro h
      apply hne
      refine le_antisymm (IsLocalRing.le_maximalIdeal (Ideal.IsPrime.ne_top inferInstance)) ?_
      have hmap : Ideal.map (algebraMap R Rm) m ≤ Q'.comap (algebraMap Rm Bm) :=
        Ideal.map_le_iff_le_comap.2 (by rw [← hPR, h])
      rwa [Localization.AtPrime.map_eq_maximalIdeal] at hmap
    have := hunr P hle hne'
    have h1 : Algebra.FormallyUnramified R (Localization.AtPrime Q') :=
      Algebra.FormallyUnramified.of_equiv ((key Q').restrictScalars R)
    exact Algebra.FormallyUnramified.of_restrictScalars R Rm (Localization.AtPrime Q')
  have hEt : Algebra.Etale Rm Bm :=
    Algebra.etale_of_isRegularLocalRing_of_ringKrullDim_eq_two Rm hdim Bm hB hunr'

  have hdisj : Disjoint (M : Set B) Q := by
    rw [Set.disjoint_left]
    rintro _ ⟨r, hr, rfl⟩ hrQ
    exact hr (hQ ▸ (Ideal.mem_comap.2 hrQ))
  let Q' : Ideal Bm := Q.map (algebraMap B Bm)
  have hQ' : Q'.IsPrime := IsLocalization.isPrime_of_isPrime_disjoint M Bm Q inferInstance hdisj
  have hcomap : Q'.comap (algebraMap B Bm) = Q :=
    IsLocalization.under_map_of_isPrime_disjoint M Bm (I := Q) inferInstance hdisj
  have hloc : IsLocalization Q.primeCompl (Localization.AtPrime Q') := by
    have h0 : IsLocalization (Q'.comap (algebraMap B Bm)).primeCompl (Localization.AtPrime Q') :=
      inferInstance
    have hsub : (Q'.comap (algebraMap B Bm)).primeCompl = Q.primeCompl := by
      ext x; rw [Ideal.mem_primeCompl_iff, Ideal.mem_primeCompl_iff, hcomap]
    exact hsub ▸ h0
  let ψ : Localization.AtPrime Q ≃ₐ[B] Localization.AtPrime Q' :=
    IsLocalization.algEquiv Q.primeCompl _ _
  have : Algebra.FormallyEtale R Rm := Algebra.FormallyEtale.of_isLocalization m.primeCompl
  have : Algebra.FormallyEtale Rm (Localization.AtPrime Q') := inferInstance
  have : Algebra.FormallyEtale R (Localization.AtPrime Q') :=
    Algebra.FormallyEtale.comp R Rm (Localization.AtPrime Q')
  exact Algebra.FormallyEtale.of_equiv (ψ.symm.restrictScalars R)

end WeilConjectures.Etale

end
