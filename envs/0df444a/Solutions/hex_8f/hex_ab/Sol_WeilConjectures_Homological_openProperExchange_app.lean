-- Prove2me | solution 1 for WeilConjectures.Homological.openProperExchange_app
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T10:09:44.559362+00:00
-- url     : https://prove2.me/submissions/21bd5d75-b19e-42b8-a05c-4ec0a2450264

import Mathlib
import Definitions.hex_6f.hex_35.Def_WeilConjectures_Etale_OpenProperExchange_OpenProperDerivedExchange

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Homological.openProperExchange_app`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale



set_option backward.isDefEq.respectTransparency.types false

namespace WeilConjectures.Homological

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale WeilConjectures.PoincareDuality.TraceFK.shriekFiniteLimitsLerayExchange

/-- The open-proper exchange on a diagram is computed objectwise -/
theorem _root_.solution {U P X V Y : Scheme.{0}} (jP : P ⟶ X) [IsOpenImmersion jP] (r : P ⟶ V)
    (g : X ⟶ Y) (jV : V ⟶ Y) [IsOpenImmersion jV] (H : IsPullback jP r g jV) (j : U ⟶ P) [IsOpenImmersion j]
    {D : Type*} [Category* D] (E : D ⥤ DerivedCategory.Plus (SmallEtaleAbelianSheaf U)) (x : D) :
    (WeilConjectures.Etale.OpenProperExchange.openProperExchange jP r g jV H j E).app x = (WeilConjectures.Etale.OpenProperExchange.openProperExchange jP r g jV H j (𝟭 (DerivedCategory.Plus (SmallEtaleAbelianSheaf U)))).app (E.obj x) := by
  rfl

end WeilConjectures.Homological
end

end
