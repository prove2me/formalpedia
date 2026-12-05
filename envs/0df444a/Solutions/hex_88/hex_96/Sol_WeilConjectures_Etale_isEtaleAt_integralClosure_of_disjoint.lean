-- Prove2me | solution 1 for WeilConjectures.Etale.isEtaleAt_integralClosure_of_disjoint
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:44:55.35846+00:00
-- url     : https://prove2.me/submissions/46a99ff6-fdd3-4971-bc96-47f5f9b78db2

import Mathlib
import Theorems.hex_dd.hex_0c.Thm_WeilConjectures_Etale_isLocalization_integralClosure_of_isIntegral

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.isEtaleAt_integralClosure_of_disjoint`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false
set_option linter.style.haveILetI false

noncomputable section

open scoped nonZeroDivisors

namespace WeilConjectures.Etale

/-- The integral closure is étale at primes avoiding the inverted elements -/
theorem _root_.solution (A B BF E : Type) [CommRing A] [CommRing B]
    [Algebra A B] [CommRing BF] [Algebra B BF]
    [IsLocalization (Algebra.algebraMapSubmonoid B A⁰) BF]
    [CommRing E] [Algebra B E] [Algebra BF E] [IsScalarTower B BF E] [Algebra.IsIntegral BF E]
    [Algebra.Etale BF E] (Q : Ideal (integralClosure B E)) [Q.IsPrime]
    (hQ : Disjoint (Q : Set (integralClosure B E))
      (Algebra.algebraMapSubmonoid (integralClosure B E) (Algebra.algebraMapSubmonoid B A⁰))) :
    Algebra.IsEtaleAt B Q := by
  haveI hlocE : IsLocalization (Algebra.algebraMapSubmonoid (integralClosure B E)
      (Algebra.algebraMapSubmonoid B A⁰)) E :=
    isLocalization_integralClosure_of_isIntegral (R := B) (Rₘ := BF) (D := E) _
  have hQp : Q.IsPrime := ‹_›
  let Q' : Ideal E := Q.map (algebraMap (integralClosure B E) E)
  haveI hQ' : Q'.IsPrime := IsLocalization.isPrime_of_isPrime_disjoint _ E Q hQp hQ.symm
  have hcomap : Q'.comap (algebraMap (integralClosure B E) E) = Q :=
    IsLocalization.comap_map_of_isPrime_disjoint _ E hQp hQ.symm
  haveI hloc : IsLocalization.AtPrime (Localization.AtPrime Q')
      (Q'.comap (algebraMap (integralClosure B E) E)) :=
    IsLocalization.isLocalization_isLocalization_atPrime_isLocalization
      (Algebra.algebraMapSubmonoid (integralClosure B E) (Algebra.algebraMapSubmonoid B A⁰))
      (Localization.AtPrime Q') Q'
  have hM : (Q'.comap (algebraMap (integralClosure B E) E)).primeCompl = Q.primeCompl := by
    ext x
    simp only [Ideal.mem_primeCompl_iff, hcomap]
  haveI : IsLocalization.AtPrime (Localization.AtPrime Q') Q := by
    unfold IsLocalization.AtPrime
    rw [← hM]
    exact hloc
  haveI : Algebra.FormallyEtale B BF :=
    Algebra.FormallyEtale.of_isLocalization (Algebra.algebraMapSubmonoid B A⁰)
  haveI : Algebra.FormallyEtale B E := Algebra.FormallyEtale.comp B BF E
  haveI : Algebra.FormallyEtale E (Localization.AtPrime Q') :=
    Algebra.FormallyEtale.of_isLocalization Q'.primeCompl
  haveI : Algebra.FormallyEtale B (Localization.AtPrime Q') :=
    Algebra.FormallyEtale.comp B E _
  let e : Localization.AtPrime Q' ≃ₐ[integralClosure B E] Localization.AtPrime Q :=
    IsLocalization.algEquiv Q.primeCompl _ _
  exact Algebra.FormallyEtale.of_equiv (e.restrictScalars B)

end WeilConjectures.Etale
end

end
