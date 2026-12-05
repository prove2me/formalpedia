-- Prove2me | solution 1 for WeilConjectures.Etale.isUnramifiedAt_integralClosure_tensor_adjoinRoot_of_isGaloisGroup
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T15:57:04.620995+00:00
-- url     : https://prove2.me/submissions/43390d1d-d73c-4523-ae44-722174885404

import Mathlib
import Theorems.hex_d6.hex_59.Thm_WeilConjectures_Etale_exists_abhyankar_data_of_isGaloisGroup
import Theorems.hex_db.hex_21.Thm_WeilConjectures_Etale_isUnramifiedAt_integralClosure_tensor_adjoinRoot

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.isUnramifiedAt_integralClosure_tensor_adjoinRoot_of_isGaloisGroup`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

open Polynomial TensorProduct IsLocalRing

namespace WeilConjectures.Etale

set_option maxHeartbeats 300000 in

/-- Unramifiedness after adjoining an n-th root of the uniformizer (local Galois case) -/
theorem _root_.solution
    {A K L : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] [Field K] [Field L]
    [Algebra A K] [IsFractionRing A K] [Algebra K L] [Algebra A L] [IsScalarTower A K L]
    (G : Type*) [Group G] [Finite G] [MulSemiringAction G L] [IsGaloisGroup G K L]
    (π : A) (hπ : Irreducible π) (n : ℕ) (hG : Nat.card G = n) (hn : IsUnit (n : A))
    (Q : Ideal (integralClosure (AdjoinRoot (X ^ n - C π)) (AdjoinRoot (X ^ n - C π) ⊗[A] L)))
    [Q.IsPrime]
    (hQ : integralClosureTensorMap A (integralClosure A L) L (AdjoinRoot (X ^ n - C π))
      (algebraMap A _ π) ∈ Q) :
    Algebra.IsUnramifiedAt (AdjoinRoot (X ^ n - C π)) Q := by
  have : FiniteDimensional K L := IsGaloisGroup.finiteDimensional G K L
  have : IsGalois K L := IsGaloisGroup.isGalois G K L
  have hded : IsDedekindDomain (integralClosure A L) := integralClosure.isDedekindDomain A K L
  set f := integralClosureTensorMap A (integralClosure A L) L (AdjoinRoot (X ^ n - C π))
  let m : Ideal (integralClosure A L) := Q.comap f
  have hmp : m.IsPrime := Ideal.comap_isPrime f Q
  have hAL : Function.Injective (algebraMap A L) := by
    rw [IsScalarTower.algebraMap_eq A K L]
    exact (algebraMap K L).injective.comp (IsFractionRing.injective A K)
  have hπm : algebraMap A (integralClosure A L) π ∈ m := hQ
  have hm0 : m ≠ ⊥ := by
    intro h0
    rw [h0, Ideal.mem_bot] at hπm
    apply hπ.ne_zero
    apply hAL
    rw [IsScalarTower.algebraMap_apply A (integralClosure A L) L, hπm, map_zero, map_zero]
  have hmax : m.IsMaximal := Ideal.IsPrime.isMaximal hmp hm0
  obtain ⟨hdvr, hnoeth, hess, hlocal, hsep, πB, e, d, w, hπB, hπB0, he, hd, hne, heB, hw⟩ :=
    exists_abhyankar_data_of_isGaloisGroup (K := K) G π hπ n hG hn m
  subst hne
  have : IsFractionRing (integralClosure A L) L :=
    integralClosure.isFractionRing_of_finite_extension (A := A) (K := K) (L := L)
  have hmL : ∀ s : m.primeCompl, IsUnit (algebraMap (integralClosure A L) L s) := fun s =>
    (IsUnit.mk0 _ fun h0 => s.2 (by
      rw [← map_zero (algebraMap (integralClosure A L) L)] at h0
      rw [IsFractionRing.injective (integralClosure A L) L h0]; exact m.zero_mem))
  let _ : Algebra (Localization.AtPrime m) L :=
    (IsLocalization.lift (M := m.primeCompl) (S := Localization.AtPrime m) hmL).toAlgebra
  have : IsScalarTower (integralClosure A L) (Localization.AtPrime m) L :=
    IsScalarTower.of_algebraMap_eq fun x =>
      (IsLocalization.lift_eq (M := m.primeCompl) (S := Localization.AtPrime m) hmL x).symm
  have : IsScalarTower A (Localization.AtPrime m) L := IsScalarTower.of_algebraMap_eq fun x => by
    rw [IsScalarTower.algebraMap_apply A (integralClosure A L) L,
      IsScalarTower.algebraMap_apply A (integralClosure A L) (Localization.AtPrime m),
      ← IsScalarTower.algebraMap_apply (integralClosure A L) (Localization.AtPrime m) L]
  have : IsFractionRing (Localization.AtPrime m) L :=
    IsFractionRing.isFractionRing_of_isDomain_of_isLocalization m.primeCompl _ L
  exact isUnramifiedAt_integralClosure_tensor_adjoinRoot (BA := integralClosure A L)
    (B := Localization.AtPrime m) (L := L) m π hπ πB hπB hπB0 e d he hd heB w hw hsep Q
    (fun s hs h => hs h)

end WeilConjectures.Etale

end
