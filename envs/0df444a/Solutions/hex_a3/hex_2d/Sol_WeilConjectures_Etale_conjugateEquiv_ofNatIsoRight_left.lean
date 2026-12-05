-- Prove2me | solution 1 for WeilConjectures.Etale.conjugateEquiv_ofNatIsoRight_left
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T19:15:58.433748+00:00
-- url     : https://prove2.me/submissions/cc9b3c49-d185-4eac-a368-346e3cdca5ba

import Mathlib

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.conjugateEquiv_ofNatIsoRight_left`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory AlgebraicGeometry

namespace WeilConjectures.Etale

section Conj

variable {C D : Type*} [Category* C] [Category* D] {L₁ L₂ : C ⥤ D} {R₁ R₁' R₂ : D ⥤ C}

/-- Conjugates after replacing a right adjoint by an isomorphic one -/
theorem _root_.solution (adj₁ : L₁ ⊣ R₁) (e : R₁ ≅ R₁') (adj₂ : L₂ ⊣ R₂)
    (α : L₂ ⟶ L₁) :
    conjugateEquiv (adj₁.ofNatIsoRight e) adj₂ α = e.inv ≫ conjugateEquiv adj₁ adj₂ α := by
  ext X
  simp [conjugateEquiv_apply_app, Adjunction.ofNatIsoRight]
  have h1 := α.naturality (e.inv.app X)
  have h2 := adj₂.unit.naturality (e.inv.app X)
  simp only [Functor.id_map, Functor.comp_map] at h2
  rw [← R₂.map_comp_assoc, ← h1, R₂.map_comp_assoc, ← reassoc_of% h2]

end Conj

end WeilConjectures.Etale
end

end
