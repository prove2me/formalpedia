-- Prove2me | solution 1 for WeilConjectures.Homological.derivedSquareIso_counit
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T03:37:51.533962+00:00
-- url     : https://prove2.me/submissions/67f9852f-2ef9-4566-83fe-06d4e8273fda

import Mathlib
import Theorems.hex_34.hex_d5.Thm_WeilConjectures_Homological_mateEquiv_derivedSquareIso
import Definitions.hex_23.hex_31.Def_AlgebraicGeometry_ModulesProjPresentation
import Definitions.hex_59.hex_68.Def_WeilConjectures_zetaFunction

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Homological.derivedSquareIso_counit`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.Homological
open WeilConjectures.PoincareDuality.TraceFK (exactDerivedAdjunction)


namespace WeilConjectures.Homological

variable {A B C D : Type*} [Category* A] [Category* B] [Category* C] [Category* D]
  [Abelian A] [Abelian B] [Abelian C] [Abelian D]
  [HasDerivedCategory A] [HasDerivedCategory B] [HasDerivedCategory C] [HasDerivedCategory D]
  {L₁ : A ⥤ B} {R₁ : B ⥤ A} {L₂ : C ⥤ D} {R₂ : D ⥤ C} {G : A ⥤ C} {H : B ⥤ D}
  [L₁.Additive] [R₁.Additive] [L₂.Additive] [R₂.Additive] [G.Additive] [H.Additive]
  [PreservesFiniteLimits L₁] [PreservesFiniteColimits L₁]
  [PreservesFiniteLimits R₁] [PreservesFiniteColimits R₁]
  [PreservesFiniteLimits L₂] [PreservesFiniteColimits L₂]
  [PreservesFiniteLimits R₂] [PreservesFiniteColimits R₂]
  [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  [PreservesFiniteLimits H] [PreservesFiniteColimits H]
  (a₁ : L₁ ⊣ R₁) (a₂ : L₂ ⊣ R₂)

/-- Derived squares of mates and the counits of derived adjunctions -/
theorem _root_.solution (α : G ⋙ L₂ ≅ L₁ ⋙ H) (β : R₁ ⋙ G ≅ H ⋙ R₂)
    (hβ : mateEquiv a₁ a₂ α.hom = β.hom) (d : DerivedCategory B) :
    L₂.mapDerivedCategory.map ((derivedSquareIso β).hom.app d) ≫
        (exactDerivedAdjunction a₂).counit.app (H.mapDerivedCategory.obj d) =
      (derivedSquareIso α).hom.app (R₁.mapDerivedCategory.obj d) ≫
        H.mapDerivedCategory.map ((exactDerivedAdjunction a₁).counit.app d) := by
  have := mateEquiv_counit (exactDerivedAdjunction a₁) (exactDerivedAdjunction a₂)
    (derivedSquareIso α).hom d
  rw [mateEquiv_derivedSquareIso a₁ a₂ α β hβ] at this
  exact this

end WeilConjectures.Homological

namespace WeilConjectures.Etale

variable {U P U' P' : Scheme.{0}}
  {j : U ⟶ P}
  [IsOpenImmersion j]
  {j' : U' ⟶ P'}
  [IsOpenImmersion j']

end WeilConjectures.Etale
end

end
