-- Prove2me | solution 1 for WeilConjectures.Etale.mem_span_of_isIntegral_mul_eq
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:22:17.698859+00:00
-- url     : https://prove2.me/submissions/b5a56a1e-7dd3-40f7-acd4-45eb2db733e2

import Mathlib

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.mem_span_of_isIntegral_mul_eq`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

namespace WeilConjectures.Etale

/-- A flat normal algebra is integrally closed in its localizations -/
theorem _root_.solution
    {R S : Type*} [CommRing R] [IsDomain R] [CommRing S] [Algebra R S] [Module.Flat R S]
    (hnorm : ∀ (Q : Ideal S) [Q.IsMaximal],
      IsDomain (Localization.AtPrime Q) ∧ IsIntegrallyClosed (Localization.AtPrime Q))
    (r : R) (s : S)
    {T : Type*} [CommRing T] [Algebra S T] [Algebra R T] [IsScalarTower R S T]
    (M : Submonoid R) (hM : M ≤ nonZeroDivisors R)
    [IsLocalization (Algebra.algebraMapSubmonoid S M) T]
    (x : T) (hx : x * algebraMap R T r = algebraMap S T s) (hint : IsIntegral R x) :
    s ∈ Ideal.span {algebraMap R S r} := by
  apply Ideal.mem_of_localization_maximal
  intro Q hQ
  obtain ⟨hdom, hic⟩ := hnorm Q
  set SQ := Localization.AtPrime Q
  set F := FractionRing SQ

  have hrQ : ∀ r' : R, r' ≠ 0 → algebraMap R F r' ≠ 0 := by
    intro r' hr' h0
    have hflat : Module.Flat R SQ := Module.Flat.trans R S SQ
    have hreg : IsSMulRegular SQ r' :=
      Module.IsTorsionFree.isSMulRegular (IsRegular.of_ne_zero hr')
    have h1 : algebraMap R SQ r' = 0 := by
      rw [IsScalarTower.algebraMap_apply R SQ F] at h0
      exact (IsFractionRing.injective SQ F) (by rw [h0, map_zero])
    have : r' • (1 : SQ) = r' • (0 : SQ) := by
      rw [Algebra.smul_def, h1, smul_zero, zero_mul]
    exact one_ne_zero (hreg this)
  have hunit : ∀ m : Algebra.algebraMapSubmonoid S M,
      IsUnit (algebraMap S F (m : S)) := by
    rintro ⟨_, ⟨r', hr', rfl⟩⟩
    refine isUnit_iff_ne_zero.2 ?_
    rw [← IsScalarTower.algebraMap_apply R S F]
    exact hrQ r' (nonZeroDivisors.ne_zero (hM hr'))
  let φ : T →+* F := IsLocalization.lift (M := Algebra.algebraMapSubmonoid S M)
    (g := algebraMap S F) hunit
  have hφS : ∀ t : S, φ (algebraMap S T t) = algebraMap S F t := fun t =>
    IsLocalization.lift_eq _ t
  have hφR : ∀ t : R, φ (algebraMap R T t) = algebraMap R F t := fun t => by
    rw [IsScalarTower.algebraMap_apply R S T, hφS, ← IsScalarTower.algebraMap_apply]
  have hyint : IsIntegral SQ (φ x) := by
    refine IsIntegral.map_of_comp_eq (algebraMap R SQ) φ ?_ hint
    ext t
    simp only [RingHom.comp_apply]
    rw [hφR, ← IsScalarTower.algebraMap_apply]
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.1 hyint
  have hy : φ x * algebraMap R F r = algebraMap S F s := by
    rw [← hφR, ← hφS, ← map_mul, hx]
  rw [Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton']
  refine ⟨z, IsFractionRing.injective SQ F ?_⟩
  have e1 : algebraMap SQ F (algebraMap S SQ s) = algebraMap S F s :=
    (IsScalarTower.algebraMap_apply S SQ F s).symm
  have e2 : algebraMap SQ F (algebraMap S SQ (algebraMap R S r)) = algebraMap R F r := by
    rw [← IsScalarTower.algebraMap_apply S SQ F, ← IsScalarTower.algebraMap_apply R S F]
  rw [map_mul, hz, e2, e1, hy]

end WeilConjectures.Etale

end
