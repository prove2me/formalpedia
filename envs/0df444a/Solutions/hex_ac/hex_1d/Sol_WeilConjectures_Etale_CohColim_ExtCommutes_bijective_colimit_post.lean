-- Prove2me | solution 1 for WeilConjectures.Etale.CohColim.ExtCommutes.bijective_colimit_post
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T19:15:44.630951+00:00
-- url     : https://prove2.me/submissions/0444d87b-84ed-4f0c-90ce-99316283ab5c

import Mathlib
import Definitions.hex_a5.hex_34.Def_WeilConjectures_Etale_ExtFilteredColimits

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.CohColim.ExtCommutes.bijective_colimit_post`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits Abelian

namespace WeilConjectures.Etale.CohColim

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

universe w v u v' u'

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]

variable {K : Type u'} [Category.{v'} K]

/-- Ext commuting with a filtered colimit gives a bijective comparison map -/
theorem _root_.solution [IsFiltered K] {A : C} {D : K ⥤ C} {q : ℕ}
    [HasColimit D] [HasColimit (D ⋙ extFunctorObj.{w} A q)]
    [PreservesColimitsOfShape K (forget AddCommGrpCat.{w})]
    (h : ExtCommutes A D (colimit.cocone D) q) :
    Function.Bijective (colimit.post D (extFunctorObj.{w} A q)) := by
  have hι : ∀ (k : K) (x : Ext A (D.obj k) q),
      colimit.post D (extFunctorObj.{w} A q)
        ((colimit.cocone (D ⋙ extFunctorObj.{w} A q)).ι.app k x) =
        push (colimit.ι D k) x := fun k x ↦
    congrArg (fun φ ↦ φ x) (colimit.ι_post D (extFunctorObj.{w} A q) k)
  refine ⟨?_, fun z ↦ ?_⟩
  · rw [injective_iff_map_eq_zero]
    intro y hy
    obtain ⟨k, x, rfl⟩ := Concrete.isColimit_exists_rep _ (colimit.isColimit _) y
    rw [hι] at hy
    obtain ⟨m, f, hf⟩ := h.inj k x hy
    have hw : (D ⋙ extFunctorObj.{w} A q).map f ≫
        (colimit.cocone (D ⋙ extFunctorObj.{w} A q)).ι.app m =
        (colimit.cocone (D ⋙ extFunctorObj.{w} A q)).ι.app k :=
      (colimit.cocone (D ⋙ extFunctorObj.{w} A q)).w f
    rw [← hw, ConcreteCategory.comp_apply]
    have hf' : (D ⋙ extFunctorObj.{w} A q).map f x = 0 := hf
    rw [hf', map_zero]
  · obtain ⟨k, x, hx⟩ := h.surj z
    exact ⟨(colimit.cocone (D ⋙ extFunctorObj.{w} A q)).ι.app k x, (hι k x).trans hx⟩

section Induction

variable [EnoughInjectives C] [IsFiltered K] [HasColimitsOfShape K C]
  [HasExactColimitsOfShape K C] [∀ (D : K ⥤ C) (j : K), HasProduct (injFam D j)]

variable (A : C)

end Induction

end WeilConjectures.Etale.CohColim
end

end
