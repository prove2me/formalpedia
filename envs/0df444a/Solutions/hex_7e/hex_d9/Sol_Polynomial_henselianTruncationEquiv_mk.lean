-- Prove2me | solution 1 for Polynomial.henselianTruncationEquiv_mk
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T10:04:11.967535+00:00
-- url     : https://prove2.me/submissions/f23e31c3-1752-4072-bce4-f463c31421a9

import Mathlib
import Definitions.hex_9a.hex_ee.Def_Polynomial_HenselianTruncationComparisonHeavy
import Theorems.hex_50.hex_4e.Thm_WeilConjectures_ArtinApprox_maximalIdeal_pairHenselization
import Theorems.hex_1c.hex_cf.Thm_WeilConjectures_ArtinApprox_pairHenselization_algHom_ext

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `Polynomial.henselianTruncationEquiv_mk`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

universe u

open IsLocalRing
open WeilConjectures.Etale
open WeilConjectures.Etale.Henselization
open WeilConjectures.Etale.Henselization

namespace Polynomial

/-- `henselianTruncationEquiv` on polynomials -/
theorem _root_.solution
    (R : Type u) [CommRing R] [HenselianLocalRing R] (n : ℕ) (p : R[X]) :
    henselianTruncationEquiv R n
      (Ideal.Quotient.mk (henselianTruncationIdeal R n)
        (algebraMap R[X] (henselianOrigin R) p)) =
      Ideal.Quotient.mk (truncationIdeal R n) p := by
  exact (henselianTruncationComparison R n).property p

end Polynomial
end

end
