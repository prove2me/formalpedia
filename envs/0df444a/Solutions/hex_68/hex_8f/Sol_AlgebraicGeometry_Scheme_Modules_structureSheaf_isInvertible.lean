-- Prove2me | solution 1 for AlgebraicGeometry.Scheme.Modules.structureSheaf_isInvertible
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:10:19.38245+00:00
-- url     : https://prove2.me/submissions/1b96f095-f5c6-4dec-a2bf-22e46065c291

import Mathlib
import Definitions.hex_a9.hex_f3.Def_AlgebraicGeometry_RelativePicardFunctor

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `AlgebraicGeometry.Scheme.Modules.structureSheaf_isInvertible`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry

/-- The structure sheaf is an invertible module -/
theorem _root_.solution (X : Scheme.{u}) :
    Scheme.Modules.IsInvertible (SheafOfModules.unit X.ringCatSheaf) := by
  exact ⟨fun _ => ⟨⊤, trivial, ⟨Scheme.Modules.pullbackUnitIso _⟩⟩⟩
end

end
