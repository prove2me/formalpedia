-- Prove2me | solution 1 for WeilConjectures.Etale.shriekHigherNatIso_hom_app
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T12:01:02.249849+00:00
-- url     : https://prove2.me/submissions/a3f6c6c0-fcf0-4c0a-83c6-ced3f7072a6f

import Mathlib
import Definitions.hex_5e.hex_85.Def_WeilConjectures_Etale_HigherShriekBaseChangeAppEqDerivedDefs

attribute [local instance] WeilConjectures.Etale.derivedShriekBaseChange_preservesFiniteLimits

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.shriekHigherNatIso_hom_app`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

open CategoryTheory CategoryTheory.Limits DerivedCategory

open WeilConjectures.PoincareDuality.TraceFK (exactPlusSingleNatIso shriekHigherNatIso rightDerivedPlusReadNatIso higherDirectImageRightDerivedNatIso)

namespace WeilConjectures.Homological

section Abstrait

variable {A B C C' D D' : Type*}
  [Category* A]
  [Category* B]
  [Category* C]
  [Category* C']
  [Category* D]
  [Category* D']
  [Abelian A]
  [Abelian B]
  [Abelian C]
  [Abelian C']
  [Abelian D]
  [Abelian D']
  [HasDerivedCategory A]
  [HasDerivedCategory B]
  [HasDerivedCategory C]
  [HasDerivedCategory C']
  [HasDerivedCategory D]
  [HasDerivedCategory D']
  [EnoughInjectives C]
  [EnoughInjectives C']
  (J : A ⥤ C)
  (J' : B ⥤ C')
  (I : C ⥤ C')
  (P : C ⥤ D)
  (P' : C' ⥤ D')
  (V : D ⥤ D')
  [J.Additive]
  [J'.Additive]
  [I.Additive]
  [P.Additive]
  [P'.Additive]
  [V.Additive]
  [PreservesFiniteLimits J]
  [PreservesFiniteColimits J]
  [PreservesFiniteLimits J']
  [PreservesFiniteColimits J']
  [PreservesFiniteLimits I]
  [PreservesFiniteColimits I]
  [PreservesFiniteLimits V]
  [PreservesFiniteColimits V]

end Abstrait

end WeilConjectures.Homological

namespace WeilConjectures.Etale

open AlgebraicGeometry FiniteFields.Etale WeilConjectures.Etale WeilConjectures.Homological

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale WeilConjectures.Etale.derivedBaseChange_preservesInjective

/-- Components of the identification $R^q(j,p)_!\cong H^qRp_*j_!$ -/
theorem _root_.solution {U P Y : Scheme.{0}} (j : U ⟶ P) [IsOpenImmersion j]
    (p : P ⟶ Y) (q : ℕ) (F : SmallEtaleAbelianSheaf U) :
    (shriekHigherNatIso j p q).hom.app F =
      (DerivedCategory.Plus.homologyFunctor _ q).map
          ((smallEtalePushforward p).rightDerivedFunctorPlus.map
            ((exactPlusSingleNatIso (shriek j) 0).hom.app F)) ≫
        (rightDerivedPlusReadNatIso (smallEtalePushforward p) q ≪≫
          (higherDirectImageRightDerivedNatIso p q).symm).hom.app ((shriek j).obj F) := by
  simp only [shriekHigherNatIso, Iso.trans_hom, NatTrans.comp_app, Functor.associator_hom_app,
    Functor.associator_inv_app, Functor.isoWhiskerLeft_hom, Functor.isoWhiskerRight_hom,
    Functor.whiskerLeft_app, Functor.whiskerRight_app, Iso.symm_hom, Category.id_comp]
  repeat erw [Category.id_comp]

variable {U P Y U' P' Y' : Scheme.{0}}
  (j : U ⟶ P)
  (p : P ⟶ Y)
  (j' : U' ⟶ P')
  [IsOpenImmersion j]
  [IsOpenImmersion j']

end WeilConjectures.Etale
end

end
