-- Prove2me | solution 1 for WeilConjectures.Homological.derivedHomologyNatIso_shift
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T22:02:15.303643+00:00
-- url     : https://prove2.me/submissions/b4d59d9c-1734-408f-be81-d7b79a03987d

import Mathlib
import Theorems.hex_a3.hex_97.Thm_WeilConjectures_Homological_derivedHomologyNatIso_shift_Q
import Definitions.hex_bf.hex_01.Def_AlgebraicCurve_AdelicIndex
import Definitions.hex_3c.hex_0e.Def_AlgebraicCurve_Correspondence
import Definitions.hex_23.hex_e2.Def_AlgebraicCurve_FunctionFieldWeilPairingDivisorial
import Definitions.hex_23.hex_31.Def_AlgebraicGeometry_ModulesProjPresentation
import Definitions.hex_e9.hex_c1.Def_AlgebraicGeometry_TwoAffineOpenCover
import Definitions.hex_9e.hex_0b.Def_ModularCurve_CanonicalDivisor
import Definitions.hex_59.hex_68.Def_WeilConjectures_zetaFunction

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Homological.derivedHomologyNatIso_shift`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory CategoryTheory.Limits



open private WeilConjectures.PoincareDuality.TraceFK.derivedHomologyNatIso from Definitions.hex_b8.hex_6f.Def_WeilConjectures_PoincareDuality_TraceFKExactHomologyNat

namespace WeilConjectures.Homological

section Complexes

variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
  (F : A ⥤ B) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]


end Complexes

section Derived

variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
  [HasDerivedCategory A] [HasDerivedCategory B]

local notation "dHN" => WeilConjectures.PoincareDuality.TraceFK.derivedHomologyNatIso

/-- $H^aD(F)\cong FH^a$ commutes with shifts -/
theorem _root_.solution (F : A ⥤ B) [F.Additive] [PreservesFiniteLimits F]
    [PreservesFiniteColimits F] (n a a' : ℤ) (h : n + a = a') (M : DerivedCategory A) :
    (DerivedCategory.homologyFunctor B a).map ((F.mapDerivedCategory.commShiftIso n).hom.app M) ≫
      ((DerivedCategory.homologyFunctor B 0).shiftIso n a a' h).hom.app (F.mapDerivedCategory.obj M) ≫
      (dHN F a').hom.app M =
    (dHN F a).hom.app (M⟦n⟧) ≫
      F.map (((DerivedCategory.homologyFunctor A 0).shiftIso n a a' h).hom.app M) := by
  let τ₁ : shiftFunctor (DerivedCategory A) n ⋙ F.mapDerivedCategory ⋙
      DerivedCategory.homologyFunctor B a ⟶ DerivedCategory.homologyFunctor A a' ⋙ F :=
    (Functor.associator _ _ _).inv ≫
      Functor.whiskerRight (F.mapDerivedCategory.commShiftIso n).hom
        (DerivedCategory.homologyFunctor B a) ≫ (Functor.associator _ _ _).hom ≫
      Functor.whiskerLeft F.mapDerivedCategory
        ((DerivedCategory.homologyFunctor B 0).shiftIso n a a' h).hom ≫ (dHN F a').hom
  let τ₂ : shiftFunctor (DerivedCategory A) n ⋙ F.mapDerivedCategory ⋙
      DerivedCategory.homologyFunctor B a ⟶ DerivedCategory.homologyFunctor A a' ⋙ F :=
    Functor.whiskerLeft _ (dHN F a).hom ≫ (Functor.associator _ _ _).inv ≫
      Functor.whiskerRight ((DerivedCategory.homologyFunctor A 0).shiftIso n a a' h).hom F
  have key : τ₁ = τ₂ := by
    refine Localization.natTrans_ext DerivedCategory.Q (HomologicalComplex.quasiIso A (.up ℤ))
      (fun K ↦ ?_)
    simp only [τ₁, τ₂, NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
      Functor.associator_hom_app, Functor.associator_inv_app, Category.id_comp]
    exact derivedHomologyNatIso_shift_Q F n a a' h K
  have := congr_app key M
  simpa [τ₁, τ₂] using this

end Derived

section Plus

variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
  [HasDerivedCategory A] [HasDerivedCategory B]


end Plus

end WeilConjectures.Homological
end

end
