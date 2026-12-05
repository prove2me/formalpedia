-- Prove2me | solution 1 for Polynomial.truncationProjection_mk
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T07:26:36.96744+00:00
-- url     : https://prove2.me/submissions/8885b388-0989-4a7d-b83f-b65f31bed917

import Mathlib
import Definitions.hex_fa.hex_5a.Def_Polynomial_HenselianTruncationProjections

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `Polynomial.truncationProjection_mk`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section
universe u
namespace Polynomial

/-- Projections of $R[t]/(t^{n+1})$ on classes -/
theorem _root_.solution
    (R : Type u) [CommRing R] {m n : ℕ} (h : m ≤ n) (p : R[X]) :
    truncationProjection R h (Ideal.Quotient.mk (truncationIdeal R n) p) =
      Ideal.Quotient.mk (truncationIdeal R m) p := by
  exact Ideal.Quotient.factor_mk _ p

end Polynomial
end

end
