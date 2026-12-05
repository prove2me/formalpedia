-- Prove2me | solution 1 for WeilConjectures.Etale.DerivedPushCocycle.derivedPushCompositionNatIso_hom_eq
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T08:06:06.141641+00:00
-- url     : https://prove2.me/submissions/138ff1ef-d274-4386-b4c7-d701fbeeec5e

import Mathlib
import Definitions.hex_9e.hex_90.Def_WeilConjectures_Etale_DerivedPushCocycle_DerivedPushCompositionNatIsoAssocDefs
import Theorems.hex_30.hex_16.Thm_WeilConjectures_Etale_DerivedPushCocycle_rightDerivedOfNatIso_symm

attribute [local instance] WeilConjectures.Etale.DerivedPushCocycle.derivedPushCocycle_preservesInjective WeilConjectures.Etale.DerivedPushCocycle.derivedPushCocycle_preservesInjective_comp

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.DerivedPushCocycle.derivedPushCompositionNatIso_hom_eq`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits DerivedCategory
open WeilConjectures.PoincareDuality.TraceFK

namespace WeilConjectures.Etale.DerivedPushCocycle

variable {A B C D : Type*} [Category* A] [Category* B] [Category* C] [Category* D]
  [Abelian A] [Abelian B] [Abelian C] [Abelian D]

variable [HasDerivedCategory A] [HasDerivedCategory B] [HasDerivedCategory C] [HasDerivedCategory D]

variable [EnoughInjectives A] [EnoughInjectives B]

section Schemes

open AlgebraicGeometry FiniteFields.Etale WeilConjectures.Etale


attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

/-- The composition isomorphism of derived pushforwards through the abstract composition isomorphism -/
theorem _root_.solution {X Y S : Scheme.{0}} (f : X ⟶ Y) (g : Y ⟶ S) :
    (derivedPushCompositionNatIso f g).hom =
      (rightDerivedOfNatIso (smallEtalePushforwardComp f g).symm).hom ≫
        (rightDerivedCompositionNatIso (smallEtalePushforward f) (smallEtalePushforward g)).hom := by
  rw [rightDerivedOfNatIso_symm]
  rfl

end Schemes

end WeilConjectures.Etale.DerivedPushCocycle
end

end
