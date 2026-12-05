-- Prove2me | solution 1 for AlgebraicGeometry.powerSeries_spec_stalk_normal_domain
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:43:54.540456+00:00
-- url     : https://prove2.me/submissions/f927a9fa-3ba2-4778-b424-792edd343be1

import Mathlib
import Theorems.hex_98.hex_60.Thm_AlgebraicGeometry_spec_stalk_normal_domain
import Theorems.hex_77.hex_95.Thm_PowerSeries_noetherian_normal_domain

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `AlgebraicGeometry.powerSeries_spec_stalk_normal_domain`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

universe u

open AlgebraicGeometry

/-- Stalks of $\operatorname{Spec}R[[t]]$ are normal domains -/
theorem _root_.solution
    (R : Type u) [CommRing R] [IsDomain R]
    [IsNoetherianRing R] [IsIntegrallyClosed R] (p : PrimeSpectrum (PowerSeries R)) :
    IsDomain ((Spec (.of (PowerSeries R))).presheaf.stalk p) ∧
      IsIntegrallyClosed ((Spec (.of (PowerSeries R))).presheaf.stalk p) := by
  have hSeries := PowerSeries.noetherian_normal_domain R
  let powerSeriesDomain : IsDomain (PowerSeries R) := hSeries.1
  let powerSeriesNormal : IsIntegrallyClosed (PowerSeries R) := hSeries.2.2
  exact AlgebraicGeometry.spec_stalk_normal_domain (PowerSeries R) p

end
