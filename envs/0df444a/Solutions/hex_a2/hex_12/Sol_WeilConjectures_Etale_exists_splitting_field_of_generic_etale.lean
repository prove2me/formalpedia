-- Prove2me | solution 1 for WeilConjectures.Etale.exists_splitting_field_of_generic_etale
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:55:10.772182+00:00
-- url     : https://prove2.me/submissions/433750f3-189e-411a-b668-eceeca5ed52a

import Mathlib
import Theorems.hex_64.hex_32.Thm_Algebra_Etale_exists_finite_separable_splitting_extension

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.exists_splitting_field_of_generic_etale`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false
set_option linter.style.haveILetI false

noncomputable section

open scoped TensorProduct

namespace WeilConjectures.Etale

/-- A generically étale algebra splits over a finite separable extension -/
theorem _root_.solution (F F₂ : Type) [Field F] [Field F₂] [Algebra F F₂]
    [FiniteDimensional F F₂] [Algebra.IsSeparable F F₂] (A₂ D₀ : Type) [CommRing A₂] [CommRing D₀]
    [Algebra A₂ F₂] [Algebra A₂ D₀] [Algebra.Etale F₂ (F₂ ⊗[A₂] D₀)] :
    ∃ (F₃ : Type) (_ : Field F₃) (_ : Algebra F₂ F₃) (_ : Algebra F F₃)
      (_ : IsScalarTower F F₂ F₃) (_ : Algebra A₂ F₃) (_ : IsScalarTower A₂ F₂ F₃),
      FiniteDimensional F F₃ ∧ Algebra.IsSeparable F F₃ ∧
      ∃ r : ℕ, Nonempty ((F₃ ⊗[A₂] D₀) ≃ₐ[F₃] (Fin r → F₃)) := by
  obtain ⟨L, hfin, hsep, ⟨e⟩⟩ :=
    Algebra.Etale.exists_finite_separable_splitting_extension F₂ (F₂ ⊗[A₂] D₀)
  haveI := hfin
  haveI := hsep
  refine ⟨L, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, Module.Finite.trans F₂ L, Algebra.IsSeparable.trans F F₂ L,
    Module.finrank F₂ (F₂ ⊗[A₂] D₀), ⟨?_⟩⟩
  exact (Algebra.TensorProduct.cancelBaseChange A₂ F₂ L L D₀).symm.trans e

end WeilConjectures.Etale
end

end
