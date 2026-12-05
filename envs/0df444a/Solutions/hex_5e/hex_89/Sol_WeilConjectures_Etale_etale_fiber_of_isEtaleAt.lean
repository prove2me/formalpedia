-- Prove2me | solution 1 for WeilConjectures.Etale.etale_fiber_of_isEtaleAt
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:44:32.288448+00:00
-- url     : https://prove2.me/submissions/a31adba2-e397-4caf-902e-a396f253f88c

import Mathlib
import Theorems.hex_db.hex_b5.Thm_WeilConjectures_Etale_isEtaleAt_tensor_of_isEtaleAt

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.etale_fiber_of_isEtaleAt`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false
set_option linter.style.haveILetI false

noncomputable section

open Polynomial IsLocalRing AlgebraicGeometry
open scoped TensorProduct nonZeroDivisors

namespace WeilConjectures.Etale

/-- The fibre at a field of an algebra étale along it is étale -/
theorem _root_.solution (R C Fd : Type) [CommRing R] [CommRing C] [Field Fd]
    [Algebra R C] [Algebra R Fd] [Algebra.FinitePresentation R C]
    (h : ∀ (Q : Ideal C) [Q.IsPrime], Q.comap (algebraMap R C) = RingHom.ker (algebraMap R Fd) →
      Algebra.IsEtaleAt R Q) :
    Algebra.Etale Fd (Fd ⊗[R] C) := by
  rw [← Algebra.etaleLocus_eq_univ_iff_etale]
  refine Set.eq_univ_of_forall fun P ↦ ?_
  refine Algebra.mem_etaleLocus_iff.mpr (isEtaleAt_tensor_of_isEtaleAt R Fd C P.asIdeal (h _ ?_))
  have hb : P.asIdeal.comap (Algebra.TensorProduct.includeLeft (R := R) (S := R) (A := Fd)
      (B := C)).toRingHom = ⊥ :=
    (Ideal.eq_bot_or_top _).resolve_right (Ideal.comap_isPrime _ P.asIdeal).ne_top
  ext r
  rw [RingHom.mem_ker, Ideal.mem_comap, Ideal.mem_comap]
  have hr : (Algebra.TensorProduct.includeRight (R := R) (A := Fd) (B := C)).toRingHom
      (algebraMap R C r) = (Algebra.TensorProduct.includeLeft (R := R) (S := R) (A := Fd)
        (B := C)).toRingHom (algebraMap R Fd r) := by
    change Algebra.TensorProduct.includeRight (algebraMap R C r) =
      Algebra.TensorProduct.includeLeft (S := R) (algebraMap R Fd r)
    rw [AlgHom.commutes, AlgHom.commutes]
  rw [hr, ← Ideal.mem_comap, hb, Ideal.mem_bot]

end WeilConjectures.Etale
end

end
