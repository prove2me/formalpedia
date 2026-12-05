-- Prove2me | solution 1 for WeilConjectures.Homological.natTransCommShift_of_whiskerLeft_localization
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T19:16:14.047097+00:00
-- url     : https://prove2.me/submissions/01a33dc2-6bca-407a-a2c1-2c715c2fddea

import Mathlib

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Homological.natTransCommShift_of_whiskerLeft_localization`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory

namespace WeilConjectures.Homological

/-- Commutation with shifts descends along a localization -/
theorem _root_.solution {C D E : Type*} [Category* C] [Category* D] [Category* E]
    [HasShift C ℤ] [HasShift D ℤ] [HasShift E ℤ] (L : C ⥤ D) (W : MorphismProperty C) [L.IsLocalization W]
    [L.CommShift ℤ] {G₁ G₂ : D ⥤ E} [G₁.CommShift ℤ] [G₂.CommShift ℤ] (τ : G₁ ⟶ G₂)
    [NatTrans.CommShift (Functor.whiskerLeft L τ) ℤ] : NatTrans.CommShift τ ℤ := by
  refine ⟨fun a ↦ Localization.natTrans_ext L W (fun X ↦ ?_)⟩
  have h := NatTrans.shift_app_comm (Functor.whiskerLeft L τ) a X
  simp only [Functor.commShiftIso_comp_hom_app, Functor.whiskerLeft_app, Category.assoc] at h
  have hn := τ.naturality ((L.commShiftIso a).hom.app X)
  simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app]
  rw [← cancel_epi (G₁.map ((L.commShiftIso a).hom.app X)), h]
  erw [reassoc_of% hn]

end WeilConjectures.Homological
end

end
