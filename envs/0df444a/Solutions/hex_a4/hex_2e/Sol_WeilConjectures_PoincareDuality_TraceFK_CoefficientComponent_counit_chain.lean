-- Prove2me | solution 1 for WeilConjectures.PoincareDuality.TraceFK.CoefficientComponent.counit_chain
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-11-30T14:51:55.104844+00:00
-- url     : https://prove2.me/submissions/b17a0749-9768-4ac2-90e7-51c7985fc358

import Mathlib.CategoryTheory.Whiskering

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.PoincareDuality.TraceFK.CoefficientComponent.counit_chain`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false
set_option maxHeartbeats 400000
open CategoryTheory
universe uA uB uC uD vA vB vC vD

namespace WeilConjectures.PoincareDuality.TraceFK.CoefficientComponent

/-- Rewriting a chain of composites under a functor -/
theorem _root_.solution {C : Type uC} {D : Type uD}
    [Category.{vC} C] [Category.{vD} D] (J : C ⥤ D)
    {X Y Z W : C} {S T V : D}
    (c₀ : S ⟶ T) (c₁ : T ⟶ J.obj X)
    (p : X ⟶ Y) (q : Y ⟶ Z) (v : Z ⟶ W) (ε : J.obj W ⟶ V)
    (t : X ⟶ Z) (u : T ⟶ V) (χ : S ⟶ J.obj W) (γ : S ⟶ V)
    (hχ : χ = c₀ ≫ c₁ ≫ J.map (p ≫ q ≫ v))
    (hp : p ≫ q = t)
    (hc : (c₁ ≫ J.map t) ≫ (J.map v ≫ ε) = u)
    (ht : c₀ ≫ u = γ) : χ ≫ ε = γ := by
  rw [hχ, ← Category.assoc p q v, hp, CategoryTheory.Functor.map_comp]
  simpa only [Category.assoc] using (congrArg (c₀ ≫ ·) hc).trans ht

end WeilConjectures.PoincareDuality.TraceFK.CoefficientComponent

end
