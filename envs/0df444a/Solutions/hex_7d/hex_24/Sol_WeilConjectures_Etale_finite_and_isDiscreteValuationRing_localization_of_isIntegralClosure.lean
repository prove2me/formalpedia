-- Prove2me | solution 1 for WeilConjectures.Etale.finite_and_isDiscreteValuationRing_localization_of_isIntegralClosure
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:21:30.5872+00:00
-- url     : https://prove2.me/submissions/4e6f85ec-8bf4-4d23-a16b-788e5b83af2e

import Mathlib

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.finite_and_isDiscreteValuationRing_localization_of_isIntegralClosure`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

open IsLocalRing

namespace WeilConjectures.Etale

/-- The integral closure of a Dedekind domain in a finite separable extension -/
theorem _root_.solution
    (A K L C : Type*) [CommRing A] [IsDedekindDomain A] [Field K] [Algebra A K]
    [IsFractionRing A K] [Field L] [CommRing C] [IsDomain C] [Algebra K L] [Algebra A L]
    [IsScalarTower A K L] [Algebra C L] [IsIntegralClosure C A L] [Algebra A C]
    [IsScalarTower A C L] [FiniteDimensional K L] [Algebra.IsSeparable K L] :
    Module.Finite A C ∧
      ∀ (P : Ideal C) [P.IsPrime], P ≠ ⊥ →
        IsDiscreteValuationRing (Localization.AtPrime P) := by
  refine ⟨IsIntegralClosure.finite A K L C, fun P _ hP => ?_⟩
  have : IsDedekindDomain C := IsIntegralClosure.isDedekindDomain A K L C
  exact IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain C hP _

end WeilConjectures.Etale

end
