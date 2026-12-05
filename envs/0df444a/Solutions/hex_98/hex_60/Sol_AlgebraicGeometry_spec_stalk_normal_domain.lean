-- Prove2me | solution 1 for AlgebraicGeometry.spec_stalk_normal_domain
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:10:48.291852+00:00
-- url     : https://prove2.me/submissions/8dac40a6-cc26-497e-a9e1-fa172a74a585

import Mathlib

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `AlgebraicGeometry.spec_stalk_normal_domain`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

universe u

open AlgebraicGeometry

/-- Stalks of the spectrum of a normal domain are normal domains -/
theorem _root_.solution
    (R : Type u) [CommRing R] [IsDomain R] [IsIntegrallyClosed R]
    (p : PrimeSpectrum R) :
    IsDomain ((Spec (.of R)).presheaf.stalk p) ∧
      IsIntegrallyClosed ((Spec (.of R)).presheaf.stalk p) := by
  let S : CommRingCat := CommRingCat.of R
  have _ : p.asIdeal.IsPrime := PrimeSpectrum.isPrime p
  let _ : Algebra S ((Spec S).presheaf.stalk p) := StructureSheaf.stalkAlgebra S p
  have _ : IsLocalization.AtPrime ((Spec S).presheaf.stalk p) p.asIdeal :=
    StructureSheaf.IsLocalization.to_stalk S p
  have hle : p.asIdeal.primeCompl ≤ nonZeroDivisors R :=
    Ideal.primeCompl_le_nonZeroDivisors p.asIdeal
  have hDom : IsDomain ((Spec S).presheaf.stalk p) :=
    IsLocalization.isDomain_of_le_nonZeroDivisors _ hle
  exact ⟨hDom, isIntegrallyClosed_of_isLocalization (R := R) _ p.asIdeal.primeCompl hle⟩

end
