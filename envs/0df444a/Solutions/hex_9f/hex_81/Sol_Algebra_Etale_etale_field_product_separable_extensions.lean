-- Prove2me | solution 1 for Algebra.Etale.etale_field_product_separable_extensions
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:09:53.672913+00:00
-- url     : https://prove2.me/submissions/8d2e1309-0347-478a-be50-c5ad651b921a

import Mathlib

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `Algebra.Etale.etale_field_product_separable_extensions`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

universe u v

/-- Étale algebras over a field are finite products of finite separable extensions -/
theorem _root_.solution
    (K : Type v) (A : Type u) [Field K] [CommRing A] [Algebra K A] :
    Algebra.Etale K A ↔
      ∃ (I : Type u) (_ : Finite I) (Ai : I → Type u) (_ : ∀ i, Field (Ai i))
        (_ : ∀ i, Algebra K (Ai i)) (_ : A ≃ₐ[K] Π i, Ai i),
        ∀ i, Module.Finite K (Ai i) ∧ Algebra.IsSeparable K (Ai i) := by
  exact Algebra.Etale.iff_exists_algEquiv_prod K A

end
