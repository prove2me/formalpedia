-- Prove2me | solution 1 for WeilConjectures.Etale.nontrivial_Gamma_of_nonempty
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:22:19.952215+00:00
-- url     : https://prove2.me/submissions/257776dd-21ad-4c63-915a-84006102cdfa

import Mathlib

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.nontrivial_Gamma_of_nonempty`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TensorProduct

namespace WeilConjectures.Etale

/-- Global sections of a nonempty scheme form a nonzero ring -/
theorem _root_.solution (V : Scheme.{0}) [Nonempty V] : Nontrivial Γ(V, ⊤) := by
  obtain ⟨x⟩ := ‹Nonempty V›
  refine ⟨⟨0, 1, fun h ↦ ?_⟩⟩
  have h' := congrArg (V.presheaf.germ ⊤ x trivial).hom h
  rw [map_zero, map_one] at h'
  exact zero_ne_one h'

end WeilConjectures.Etale
end

end
