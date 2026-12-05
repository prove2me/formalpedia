-- Prove2me | solution 1 for WeilConjectures.Etale.pullbackH_eq_zero_of_iso_square
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:28:18.701503+00:00
-- url     : https://prove2.me/submissions/11acb019-28c2-4ea2-824a-b0a2ec06e0d1

import Mathlib
import Definitions.hex_f9.hex_bf.Def_WeilConjectures_Etale_PullbackComp

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.pullbackH_eq_zero_of_iso_square`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry
open WeilConjectures.Etale

/-- Vanishing of a restriction map is invariant under isomorphic squares -/
theorem _root_.solution {F F' U U' : Scheme.{0}} (m : U ⟶ F)
    (m' : U' ⟶ F') (e₁ : F ≅ F') (e₂ : U ≅ U') (hsq : e₂.hom ≫ m' = m ≫ e₁.hom) (A : Ab.{1})
    (v : ℕ) (H : ∀ z, pullbackH m' A v z = 0) : ∀ z, pullbackH m A v z = 0 := by
  intro z
  have hz : pullbackH e₁.hom A v (pullbackH e₁.inv A v z) = z := by
    rw [← pullbackH_comp, e₁.hom_inv_id, pullbackH_id]
  rw [← hz, ← pullbackH_comp, ← hsq, pullbackH_comp, H, map_zero]
end

end
