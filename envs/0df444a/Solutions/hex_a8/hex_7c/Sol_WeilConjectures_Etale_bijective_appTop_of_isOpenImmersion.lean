-- Prove2me | solution 1 for WeilConjectures.Etale.bijective_appTop_of_isOpenImmersion
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:44:21.877159+00:00
-- url     : https://prove2.me/submissions/4697c862-b9f0-4797-be56-429f7ad7fb15

import Mathlib
import Theorems.hex_e5.hex_e3.Thm_WeilConjectures_Etale_bijective_comp_commRingCat
import Theorems.hex_70.hex_dc.Thm_WeilConjectures_Etale_bijective_restrict_congr

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.bijective_appTop_of_isOpenImmersion`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false
set_option linter.style.haveILetI false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing

namespace WeilConjectures.Etale

/-- Global sections through an open immersion -/
theorem _root_.solution {Z X : Scheme.{0}} (j : Z ⟶ X) [IsOpenImmersion j]
    (h : Function.Bijective (X.presheaf.map (homOfLE (le_top : j.opensRange ≤ ⊤)).op)) :
    Function.Bijective j.appTop := by
  have h' := bijective_restrict_congr (O := j ''ᵁ ⊤) (Scheme.Hom.image_top_eq_opensRange j) h
  have hn := j.naturality (homOfLE (le_top : j ''ᵁ ⊤ ≤ ⊤)).op
  obtain ⟨κ, key⟩ : ∃ κ : Opposite.op (j ⁻¹ᵁ ⊤) ⟶ Opposite.op (⊤ : Z.Opens),
      X.presheaf.map (homOfLE (le_top : j ''ᵁ ⊤ ≤ ⊤)).op ≫ (j.appIso ⊤).hom =
        j.appTop ≫ Z.presheaf.map κ :=
    ⟨_, by rw [Scheme.Hom.appIso_hom, ← Category.assoc, hn, Category.assoc, ← Functor.map_comp]; rfl⟩
  have hκ : κ = eqToHom (by rw [Scheme.Hom.preimage_top]) := Subsingleton.elim _ _
  have hk : Function.Bijective (Z.presheaf.map κ) := by
    rw [hκ, eqToHom_map]
    exact ConcreteCategory.bijective_of_isIso _
  have hl : Function.Bijective (X.presheaf.map (homOfLE (le_top : j ''ᵁ ⊤ ≤ ⊤)).op ≫
      (j.appIso ⊤).hom) :=
    bijective_comp_commRingCat _ _ h' (ConcreteCategory.bijective_of_isIso _)
  rw [key] at hl
  have e : ⇑(ConcreteCategory.hom (j.appTop ≫ Z.presheaf.map κ)) =
      ⇑(ConcreteCategory.hom (Z.presheaf.map κ)) ∘ ⇑(ConcreteCategory.hom j.appTop) :=
    funext fun x ↦ CategoryTheory.comp_apply _ _ x
  rw [e] at hl
  exact (Function.Bijective.of_comp_iff' hk _).1 hl

end WeilConjectures.Etale
end

end
