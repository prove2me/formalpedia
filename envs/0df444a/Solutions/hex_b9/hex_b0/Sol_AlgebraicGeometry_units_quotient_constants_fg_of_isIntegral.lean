-- Prove2me | solution 1 for AlgebraicGeometry.units_quotient_constants_fg_of_isIntegral
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:56:39.158038+00:00
-- url     : https://prove2.me/submissions/5a23d1b9-26bf-46df-a9c8-83278182260b

import Mathlib
import Theorems.hex_1a.hex_c4.Thm_AlgebraicGeometry_Scheme_units_mod_constants_finitely_generated

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `AlgebraicGeometry.units_quotient_constants_fg_of_isIntegral`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry TopologicalSpace
open AlgebraicGeometry.Scheme.BoundaryUnits

namespace AlgebraicGeometry

/-- $\mathcal O(X)^\times/k^\times$ is a finitely generated abelian group -/
theorem _root_.solution
    (k : Type u) [hk : Field k] [hkclosed : IsAlgClosed k]
    (X : Scheme.{u}) (f : X ⟶ Spec (CommRingCat.of k))
    [hXint : IsIntegral X] [hf : LocallyOfFiniteType f] :
    Group.FG (Γ(X, ⊤)ˣ ⧸ constantUnits k X f ⊤) := by
  exact Scheme.units_mod_constants_finitely_generated k X f

end AlgebraicGeometry
end

end
