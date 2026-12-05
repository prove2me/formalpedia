-- Prove2me | solution 1 for Polynomial.henselianTruncationPolynomialMap_surjective
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T10:12:17.470332+00:00
-- url     : https://prove2.me/submissions/02edc930-c578-4550-bc6b-2d4dae254e54

import Mathlib
import Theorems.hex_7e.hex_d9.Thm_Polynomial_henselianTruncationEquiv_mk
import Theorems.hex_50.hex_4e.Thm_WeilConjectures_ArtinApprox_maximalIdeal_pairHenselization
import Theorems.hex_1c.hex_cf.Thm_WeilConjectures_ArtinApprox_pairHenselization_algHom_ext

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `Polynomial.henselianTruncationPolynomialMap_surjective`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section
universe u
namespace Polynomial

/-- $R[t]\to R\langle t\rangle/(t^{n+1})$ is surjective -/
theorem _root_.solution
    (R : Type u) [CommRing R] [HenselianLocalRing R] (n : ℕ) :
    Function.Surjective (fun p : R[X] ↦
      Ideal.Quotient.mk (henselianTruncationIdeal R n)
        (algebraMap R[X] (henselianOrigin R) p)) := by
  intro z
  obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective (henselianTruncationEquiv R n z)
  refine ⟨p, (henselianTruncationEquiv R n).injective ?_⟩
  exact (henselianTruncationEquiv_mk R n p).trans hp

end Polynomial
end

end
