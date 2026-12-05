-- Prove2me | solution 1 for WeilConjectures.Etale.shriekPushId_single
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T10:50:42.24315+00:00
-- url     : https://prove2.me/submissions/44e6d1b1-55a5-4db8-8c0e-c2bdd9e396cf

import Mathlib
import Definitions.hex_88.hex_69.Def_WeilConjectures_Etale_ShriekPushIdSingleDefs
import Theorems.hex_95.hex_8c.Thm_WeilConjectures_Homological_rightDerivedExactNatIso_single_of_iso_id

attribute [local instance] WeilConjectures.Etale.c13diShriekLimits

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.shriekPushId_single`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false
noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

open WeilConjectures.TraceFormula.Proj (derivedPush)
open WeilConjectures.PoincareDuality.TraceFK (rightDerivedExactNatIso exactPlusSingleNatIso)

local notation "Sp" => DerivedCategory.Plus.singleFunctor

namespace WeilConjectures.Etale

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

set_option backward.isDefEq.respectTransparency.types false in

/-- The identification $R(1)_*1_!\cong\mathrm{id}$ on single complexes -/
theorem _root_.solution (X : Scheme.{0}) (n : ℤ) (G : SmallEtaleAbelianSheaf X) :
    (Functor.isoWhiskerRight (shriekIdPlus X) (derivedPush (𝟙 X)) ≪≫ Functor.leftUnitor _ ≪≫
        pushIdPlus X).hom.app ((Sp _ n).obj G) =
      (derivedPush (𝟙 X)).map ((exactPlusSingleNatIso (shriek (𝟙 X)) n).hom.app G) ≫
        (rightDerivedExactNatIso (smallEtalePushforward (𝟙 X))).hom.app ((Sp _ n).obj ((shriek (𝟙 X)).obj G)) ≫
        (exactPlusSingleNatIso (smallEtalePushforward (𝟙 X)) n).hom.app ((shriek (𝟙 X)).obj G) ≫
        (Sp _ n).map ((smallEtalePushforwardId X).hom.app ((shriek (𝟙 X)).obj G) ≫ (shriekIdIso X).hom.app G) := by
  have h1 := WeilConjectures.Homological.rightDerivedExactNatIso_single_of_iso_id (shriek (𝟙 X))
    (shriekIdIso X) n G
  have h2 := WeilConjectures.Homological.rightDerivedExactNatIso_single_of_iso_id
    (smallEtalePushforward (𝟙 X)) (smallEtalePushforwardId X) n G
  have hs : (shriekIdPlus X).hom.app ((Sp _ n).obj G) =
      (exactPlusSingleNatIso (shriek (𝟙 X)) n).hom.app G ≫ (Sp _ n).map ((shriekIdIso X).hom.app G) := by
    rw [shriekIdPlus, Iso.trans_hom, NatTrans.comp_app, Iso.symm_hom, ← Iso.app_inv, Iso.inv_comp_eq, Iso.app_hom]
    exact h1.symm
  have hp : (pushIdPlus X).hom.app ((Sp _ n).obj G) =
      (rightDerivedExactNatIso (smallEtalePushforward (𝟙 X))).hom.app ((Sp _ n).obj G) ≫
        (exactPlusSingleNatIso (smallEtalePushforward (𝟙 X)) n).hom.app G ≫
        (Sp _ n).map ((smallEtalePushforwardId X).hom.app G) := h2.symm
  have n1 := (rightDerivedExactNatIso (smallEtalePushforward (𝟙 X))).hom.naturality
    ((Sp _ n).map ((shriekIdIso X).hom.app G))
  have n2 := (exactPlusSingleNatIso (smallEtalePushforward (𝟙 X)) n).hom.naturality ((shriekIdIso X).hom.app G)
  have n3 := (smallEtalePushforwardId X).hom.naturality ((shriekIdIso X).hom.app G)
  simp only [Functor.comp_map, Functor.id_map] at n2 n3
  rw [Iso.trans_hom, Iso.trans_hom, NatTrans.comp_app, NatTrans.comp_app, Functor.isoWhiskerRight_hom,
    Functor.whiskerRight_app, Functor.leftUnitor_hom_app]
  erw [Category.id_comp]
  rw [hs, hp, Functor.map_comp, Category.assoc]
  erw [reassoc_of% n1]
  rw [reassoc_of% n2, ← Functor.map_comp]
  erw [n3]

end WeilConjectures.Etale
end

end
