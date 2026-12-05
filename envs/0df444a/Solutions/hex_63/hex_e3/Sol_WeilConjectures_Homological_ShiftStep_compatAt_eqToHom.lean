-- Prove2me | solution 1 for WeilConjectures.Homological.ShiftStep.compatAt_eqToHom
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T10:09:21.852652+00:00
-- url     : https://prove2.me/submissions/d66404f0-f5dd-4774-b729-8155af22035a

import Mathlib
import Definitions.hex_91.hex_33.Def_WeilConjectures_Homological_ShiftStep_ShiftStep
import Definitions.hex_0a.hex_7f.Def_WeilConjectures_PoincareDuality_TraceFKLerayDominatedNat

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Homological.ShiftStep.compatAt_eqToHom`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

set_option backward.isDefEq.respectTransparency.types false

namespace WeilConjectures.Homological

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale WeilConjectures.PoincareDuality.TraceFK.shriekFiniteLimitsLerayDom

open ShiftStep in

/-- Compatibility at an object of transports along equal indices -/
theorem _root_.solution {𝒞 𝒟 : Type*} [Category* 𝒞] [Category* 𝒟] [HasShift 𝒞 ℤ] [HasShift 𝒟 ℤ]
    {ι : Type*} {D : Type*} [Category* D] (F : ι → (𝒞 ⥤ 𝒟)) (σ : ∀ i, ShiftStep (F i)) {i i' : ι} (h : i = i')
    (E : D ⥤ 𝒞) (x : D) (h1 : (E ⋙ shiftFunctor 𝒞 (1 : ℤ)) ⋙ F i = (E ⋙ shiftFunctor 𝒞 (1 : ℤ)) ⋙ F i')
    (h0 : E ⋙ F i = E ⋙ F i') :
    ShiftStep.CompatAt (σ i) (σ i') (E.obj x) ((eqToHom h1).app x) ((eqToHom h0).app x) := by
  subst h
  simp [ShiftStep.CompatAt]

end WeilConjectures.Homological
end

end
