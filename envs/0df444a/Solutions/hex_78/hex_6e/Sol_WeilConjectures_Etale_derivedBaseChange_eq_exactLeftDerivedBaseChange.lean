-- Prove2me | solution 1 for WeilConjectures.Etale.derivedBaseChange_eq_exactLeftDerivedBaseChange
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T08:06:07.017455+00:00
-- url     : https://prove2.me/submissions/402721aa-872c-41b1-a9fc-7bb5a3ed5bc9

import Mathlib
import Definitions.hex_b3.hex_6e.Def_WeilConjectures_Etale_ExactLeftDerivedBaseChangeFacAppQuotientDefs

attribute [local instance] WeilConjectures.Etale.derivedBaseChangeComplex_preservesInjective

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.derivedBaseChange_eq_exactLeftDerivedBaseChange`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits DerivedCategory
open AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

namespace WeilConjectures.Homological

variable {A B C D : Type*} [Category* A] [Category* B] [Category* C] [Category* D]
  [Abelian A] [Abelian B] [Abelian C] [Abelian D]
  [HasDerivedCategory A] [HasDerivedCategory B] [HasDerivedCategory C] [HasDerivedCategory D]
  [EnoughInjectives A] [EnoughInjectives B] [EnoughInjectives D]
  {L₁ : A ⥤ B} {R₁ : B ⥤ A} {L₂ : C ⥤ D} {R₂ : D ⥤ C} {P : A ⥤ C} {P' : B ⥤ D}
  [L₁.Additive] [R₁.Additive] [L₂.Additive] [R₂.Additive] [P.Additive] [P'.Additive]
  [PreservesFiniteLimits L₁] [PreservesFiniteColimits L₁]
  [PreservesFiniteLimits L₂] [PreservesFiniteColimits L₂]
  [R₁.PreservesInjectiveObjects] [P'.PreservesInjectiveObjects]

end WeilConjectures.Homological

namespace WeilConjectures.Etale

open WeilConjectures.Homological

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

variable {X Y X' Y' : Scheme.{0}} {f : Y ⟶ X} {g : X' ⟶ X} {f' : Y' ⟶ X'} {g' : Y' ⟶ Y}

/-- The derived base change map for schemes is an instance of the abstract construction -/
theorem _root_.solution (w : g' ≫ f = f' ≫ g) :
    derivedBaseChange w =
      exactLeftDerivedBaseChange (smallEtalePullbackPushforwardAdjunction g')
        (smallEtalePullbackPushforwardAdjunction g) (smallEtalePushforwardExchange w) := by
  rfl

end WeilConjectures.Etale
end

end
