-- Prove2me | solution 1 for WeilConjectures.Etale.rightDerivedPlusReadNatIso_hom_app_pushforward
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T07:53:57.05915+00:00
-- url     : https://prove2.me/submissions/f91356ce-3b3f-4f2c-8b28-7cca5652f1e3

import Mathlib
import Definitions.hex_e1.hex_02.Def_WeilConjectures_PoincareDuality_TraceFKDerivedPlusRightDerivedNat
import Definitions.hex_c2.hex_17.Def_WeilConjectures_Etale_MapHomotopyCategoryPlusExchange

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.rightDerivedPlusReadNatIso_hom_app_pushforward`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.PoincareDuality.TraceFK (derivedPushReadbackIso rightDerivedPlusReadNatIso)

namespace WeilConjectures.Etale

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale WeilConjectures.Etale.derivedBaseChange_preservesInjective

/-- Reading $H^nRp_*$ as $R^np_*$ through the chosen injective resolution -/
theorem _root_.solution {W Z : Scheme.{0}} (p : W ⟶ Z)
    (G : SmallEtaleAbelianSheaf W) (n : ℕ) :
    (rightDerivedPlusReadNatIso (smallEtalePushforward p) n).hom.app G =
      (derivedPushReadbackIso (smallEtalePushforward p) (injectiveResolution G) n ≪≫
        ((injectiveResolution G).isoRightDerivedObj (smallEtalePushforward p) n).symm).hom := rfl

end WeilConjectures.Etale
end

end
