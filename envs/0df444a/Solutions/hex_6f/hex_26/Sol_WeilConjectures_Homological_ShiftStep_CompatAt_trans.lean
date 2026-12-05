-- Prove2me | solution 1 for WeilConjectures.Homological.ShiftStep.CompatAt.trans
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:30:02.261388+00:00
-- url     : https://prove2.me/submissions/37919a1a-9aa9-4d2b-b542-1785b358e424

import Mathlib
import Definitions.hex_91.hex_33.Def_WeilConjectures_Homological_ShiftStep_ShiftStep

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Homological.ShiftStep.CompatAt.trans`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory

namespace WeilConjectures.Homological

variable {𝒞 𝒟 ℰ ℱ : Type*} [Category* 𝒞] [Category* 𝒟] [Category* ℰ] [Category* ℱ]
  [HasShift 𝒞 ℤ] [HasShift 𝒟 ℤ] [HasShift ℰ ℤ] [HasShift ℱ ℤ]

namespace ShiftStep

/-- Composites of maps compatible at an object are compatible -/
theorem _root_.solution {Φ Ψ Θ : 𝒞 ⥤ 𝒟} {σ : ShiftStep Φ} {σ' : ShiftStep Ψ} {σ'' : ShiftStep Θ} {K : 𝒞}
    {f : Φ.obj (K⟦(1 : ℤ)⟧) ⟶ Ψ.obj (K⟦(1 : ℤ)⟧)} {g : Φ.obj K ⟶ Ψ.obj K}
    {f' : Ψ.obj (K⟦(1 : ℤ)⟧) ⟶ Θ.obj (K⟦(1 : ℤ)⟧)} {g' : Ψ.obj K ⟶ Θ.obj K}
    (h : CompatAt σ σ' K f g) (h' : CompatAt σ' σ'' K f' g') : CompatAt σ σ'' K (f ≫ f') (g ≫ g') := by
  unfold CompatAt at *
  rw [Category.assoc, h', reassoc_of% h, Functor.map_comp]

end ShiftStep

end WeilConjectures.Homological
end

end
