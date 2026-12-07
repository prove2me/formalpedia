-- Prove2me | solution 1 for WeilConjectures.PoincareDuality.TraceFK.rightDerivedCompositionNatIso_fac
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-11-30T14:56:07.775373+00:00
-- url     : https://prove2.me/submissions/836466f7-d838-475c-a73f-131fb095cb71

import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus
import Mathlib.CategoryTheory.Preadditive.Injective.Preserves
import Definitions.hex_f7.hex_61.Def_WeilConjectures_PoincareDuality_TraceFKDerivedComposeNat

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.PoincareDuality.TraceFK.rightDerivedCompositionNatIso_fac`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

open private WeilConjectures.PoincareDuality.TraceFK.composeDerivedHom WeilConjectures.PoincareDuality.TraceFK.composeDerivedHom_fac WeilConjectures.PoincareDuality.TraceFK.composeDerivedUnit from Definitions.hex_f7.hex_61.Def_WeilConjectures_PoincareDuality_TraceFKDerivedComposeNat

noncomputable section

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits DerivedCategory

namespace WeilConjectures.PoincareDuality.TraceFK
open private composeDerivedHom composeDerivedHom_fac composeDerivedUnit from Definitions.hex_f7.hex_61.Def_WeilConjectures_PoincareDuality_TraceFKDerivedComposeNat

variable {A B C : Type*} [Category* A] [Category* B] [Category* C]
  [Abelian A] [Abelian B] [Abelian C]
  [HasDerivedCategory A] [HasDerivedCategory B] [HasDerivedCategory C]
  [EnoughInjectives A] [EnoughInjectives B]
  (F : A ⥤ B) (G : B ⥤ C) [F.Additive] [G.Additive]

/-- The composition isomorphism of right derived functors is compatible with the units -/
theorem _root_.solution [F.PreservesInjectiveObjects]
    (K : HomotopyCategory.Plus A) :
    (F ⋙ G).rightDerivedFunctorPlusUnit.app K ≫
      (rightDerivedCompositionNatIso F G).hom.app (DerivedCategory.Plus.Qh.obj K) =
      (Functor.whiskerRight (Functor.mapHomotopyCategoryPlusCompIso (Iso.refl (F ⋙ G))).inv _ ≫
        (Functor.associator _ _ _).hom ≫
        Functor.whiskerLeft _ G.rightDerivedFunctorPlusUnit ≫
        (Functor.associator _ _ _).inv ≫
        Functor.whiskerRight F.rightDerivedFunctorPlusUnit _ ≫
        (Functor.associator _ _ _).hom).app K := by
  change (F ⋙ G).rightDerivedFunctorPlusUnit.app K ≫
    (composeDerivedHom F G).app (DerivedCategory.Plus.Qh.obj K) =
      (composeDerivedUnit F G).app K
  exact composeDerivedHom_fac F G K

end WeilConjectures.PoincareDuality.TraceFK
end

end
