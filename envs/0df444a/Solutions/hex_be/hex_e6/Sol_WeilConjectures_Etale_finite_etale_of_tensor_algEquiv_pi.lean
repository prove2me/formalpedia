-- Prove2me | solution 1 for WeilConjectures.Etale.finite_etale_of_tensor_algEquiv_pi
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:44:46.336158+00:00
-- url     : https://prove2.me/submissions/3b5ffd20-fb2f-435b-8287-c24ce38b8013

import Mathlib
import Theorems.hex_4a.hex_a5.Thm_Algebra_finite_etale_of_faithfullyFlat_baseChange

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.finite_etale_of_tensor_algEquiv_pi`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false
set_option linter.style.haveILetI false

noncomputable section

open TensorProduct

namespace WeilConjectures.Etale

/-- An algebra split after a faithfully flat base change is finite étale -/
theorem _root_.solution (R B S : Type) [CommRing R] [CommRing B]
    [CommRing S] [Algebra R B] [Algebra R S] [Module.FaithfullyFlat R S] (r : ℕ) :
    letI : Algebra S (B ⊗[R] S) := Algebra.TensorProduct.rightAlgebra
    Nonempty ((B ⊗[R] S) ≃ₐ[S] (Fin r → S)) → Module.Finite R B ∧ Algebra.Etale R B := by
  letI : Algebra S (B ⊗[R] S) := Algebra.TensorProduct.rightAlgebra
  rintro ⟨e⟩
  let c : (S ⊗[R] B) ≃ₐ[S] (B ⊗[R] S) :=
    AlgEquiv.ofRingEquiv (f := (Algebra.TensorProduct.comm R S B).toRingEquiv) fun s ↦ by
      change Algebra.TensorProduct.comm R S B (s ⊗ₜ[R] 1) = 1 ⊗ₜ[R] s
      rw [Algebra.TensorProduct.comm_tmul]
  let e' : (S ⊗[R] B) ≃ₐ[S] (Fin r → S) := c.trans e
  haveI : Module.Finite S (S ⊗[R] B) := Module.Finite.equiv e'.symm.toLinearEquiv
  haveI : Algebra.Etale S (Fin r → S) :=
    { formallyEtale := inferInstance, finitePresentation := inferInstance }
  haveI : Algebra.Etale S (S ⊗[R] B) := Algebra.Etale.of_equiv e'.symm
  exact Algebra.finite_etale_of_faithfullyFlat_baseChange R B S

end WeilConjectures.Etale
end

end
