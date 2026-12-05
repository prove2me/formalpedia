-- Prove2me | solution 1 for WeilConjectures.Homological.ShiftStep.id_comp_eq
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T10:09:26.689994+00:00
-- url     : https://prove2.me/submissions/27906be8-7390-47bd-b64f-402c25ff087e

import Mathlib
import Theorems.hex_76.hex_c4.Thm_WeilConjectures_Homological_ShiftStep_comp_app
import Theorems.hex_60.hex_21.Thm_WeilConjectures_Homological_ShiftStep_id_app
import Definitions.hex_0a.hex_7f.Def_WeilConjectures_PoincareDuality_TraceFKLerayDominatedNat

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Homological.ShiftStep.id_comp_eq`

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

/-- The identity step is a left unit for composition of steps -/
theorem _root_.solution {𝒞 𝒟 : Type*} [Category* 𝒞] [Category* 𝒟] [HasShift 𝒞 ℤ] [HasShift 𝒟 ℤ]
    {Φ : 𝒞 ⥤ 𝒟} (σ : ShiftStep Φ) : (ShiftStep.id 𝒞).comp σ = σ := by
  ext K
  rw [ShiftStep.comp_app, ShiftStep.id_app, CategoryTheory.Functor.map_id, Category.id_comp]
  rfl

end WeilConjectures.Homological
end

end
