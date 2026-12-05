-- Prove2me | solution 1 for Polynomial.truncation_kerAugmentation
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:11:06.592648+00:00
-- url     : https://prove2.me/submissions/6a663a9b-fc78-4c55-a60f-27811ed7d0bb

import Mathlib
import Definitions.hex_57.hex_b7.Def_Polynomial_PolynomialLocalTruncation

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `Polynomial.truncation_kerAugmentation`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

universe u

namespace Polynomial

/-- The kernel of $t\mapsto0$ on $R[t]/(t^{n+1})$ -/
theorem _root_.solution
    (R : Type u) [CommRing R] (n : ℕ) :
    RingHom.ker (truncationAugmentation R n) =
      Ideal.span { Ideal.Quotient.mk (truncationIdeal R n) (X : R[X]) } := by
  apply le_antisymm
  · intro z hz
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective z
    change p.coeff 0 = 0 at hz
    obtain ⟨q, hq⟩ := X_dvd_iff.mpr hz
    rw [hq, map_mul]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
  · apply (Ideal.span_singleton_le_iff_mem _).mpr
    change (X : R[X]).coeff 0 = 0
    exact coeff_X_zero

end Polynomial
end

end
