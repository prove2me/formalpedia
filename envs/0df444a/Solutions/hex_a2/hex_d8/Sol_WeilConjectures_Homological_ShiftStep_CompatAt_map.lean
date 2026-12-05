-- Prove2me | solution 1 for WeilConjectures.Homological.ShiftStep.CompatAt.map
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T10:09:17.350998+00:00
-- url     : https://prove2.me/submissions/f56ac15c-51b2-4047-b37d-394a89764667

import Mathlib
import Theorems.hex_76.hex_c4.Thm_WeilConjectures_Homological_ShiftStep_comp_app
import Definitions.hex_0a.hex_7f.Def_WeilConjectures_PoincareDuality_TraceFKLerayDominatedNat

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Homological.ShiftStep.CompatAt.map`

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

/-- Compatibility with shift steps is preserved by applying a functor with a step -/
theorem _root_.solution {𝒞 𝒟 ℰ : Type*} [Category* 𝒞] [Category* 𝒟] [Category* ℰ] [HasShift 𝒞 ℤ]
    [HasShift 𝒟 ℤ] [HasShift ℰ ℤ] {Φ Ψ : 𝒞 ⥤ 𝒟} {Λ : 𝒟 ⥤ ℰ} {σ : ShiftStep Φ} {σ' : ShiftStep Ψ}
    (σΛ : ShiftStep Λ) {K : 𝒞} {f : Φ.obj (K⟦(1 : ℤ)⟧) ⟶ Ψ.obj (K⟦(1 : ℤ)⟧)} {g : Φ.obj K ⟶ Ψ.obj K}
    (h : ShiftStep.CompatAt σ σ' K f g) :
    ShiftStep.CompatAt (σ.comp σΛ) (σ'.comp σΛ) K (Λ.map f) (Λ.map g) := by
  have hn := σΛ.naturality g
  simp only [Functor.comp_map] at hn
  unfold ShiftStep.CompatAt at h ⊢
  rw [ShiftStep.comp_app, ShiftStep.comp_app, ← Functor.map_comp_assoc, h, Functor.map_comp, Category.assoc,
    Category.assoc, hn]

end WeilConjectures.Homological
end

end
