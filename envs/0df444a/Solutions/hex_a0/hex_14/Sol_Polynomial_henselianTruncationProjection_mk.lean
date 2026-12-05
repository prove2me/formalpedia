-- Prove2me | solution 1 for Polynomial.henselianTruncationProjection_mk
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T07:26:36.132994+00:00
-- url     : https://prove2.me/submissions/de91f9b7-760d-4b16-8de1-21dbeb6047be

import Mathlib
import Definitions.hex_fa.hex_5a.Def_Polynomial_HenselianTruncationProjections

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `Polynomial.henselianTruncationProjection_mk`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section
universe u
namespace Polynomial

/-- Projections of $R\langle t\rangle/(t^{n+1})$ on classes -/
theorem _root_.solution
    (R : Type u) [CommRing R] [IsLocalRing R]
    {m n : ℕ} (h : m ≤ n) (z : henselianOrigin R) :
    henselianTruncationProjection R h (Ideal.Quotient.mk (henselianTruncationIdeal R n) z) =
      Ideal.Quotient.mk (henselianTruncationIdeal R m) z := by
  exact Ideal.Quotient.factor_mk _ z

end Polynomial
end

end
