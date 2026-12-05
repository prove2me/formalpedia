-- Prove2me | solution 1 for WeilConjectures.Homological.homologyFunctor_shiftIso_hom_app_Q
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T03:26:59.676253+00:00
-- url     : https://prove2.me/submissions/d4efbda2-100d-45c3-b789-96ecd95bd1e5

import Mathlib
import Definitions.hex_bf.hex_01.Def_AlgebraicCurve_AdelicIndex
import Definitions.hex_3c.hex_0e.Def_AlgebraicCurve_Correspondence
import Definitions.hex_db.hex_4c.Def_AlgebraicCurve_CurveModel
import Definitions.hex_23.hex_e2.Def_AlgebraicCurve_FunctionFieldWeilPairingDivisorial
import Definitions.hex_60.hex_ad.Def_AlgebraicCurve_IsCurveOver
import Definitions.hex_23.hex_31.Def_AlgebraicGeometry_ModulesProjPresentation
import Definitions.hex_94.hex_b3.Def_AlgebraicGeometry_SmoothProperCurveBase
import Definitions.hex_e9.hex_c1.Def_AlgebraicGeometry_TwoAffineOpenCover
import Definitions.hex_9e.hex_0b.Def_ModularCurve_CanonicalDivisor
import Definitions.hex_af.hex_02.Def_WeilConjectures_projectiveSpace
import Definitions.hex_59.hex_68.Def_WeilConjectures_zetaFunction

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Homological.homologyFunctor_shiftIso_hom_app_Q`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory CategoryTheory.Limits


namespace WeilConjectures.Homological

section Complexes

variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
  (F : A ⥤ B) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]


end Complexes

section Derived

variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
  [HasDerivedCategory A] [HasDerivedCategory B]


omit [Abelian B] [HasDerivedCategory B] in

/-- The shift identification of cohomology on the image of a complex -/
theorem _root_.solution (n a a' : ℤ) (h : n + a = a') (K : CochainComplex A ℤ) :
    (DerivedCategory.homologyFunctor A a).map ((DerivedCategory.Q.commShiftIso n).hom.app K) ≫
        ((DerivedCategory.homologyFunctor A 0).shiftIso n a a' h).hom.app (DerivedCategory.Q.obj K) =
      (DerivedCategory.homologyFunctorFactors A a).hom.app (K⟦n⟧) ≫
        ((HomologicalComplex.homologyFunctor A (.up ℤ) 0).shiftIso n a a' h).hom.app K ≫
        (DerivedCategory.homologyFunctorFactors A a').inv.app K := by
  have := DerivedCategory.shiftMap_homologyFunctor_map_Q (𝟙 (K⟦n⟧)) a a' h
  simp only [Functor.shiftMap, ShiftedHom.map, CategoryTheory.Functor.map_id, Category.id_comp] at this
  exact this

end Derived

section Plus

variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
  [HasDerivedCategory A] [HasDerivedCategory B]


end Plus

end WeilConjectures.Homological
end

end
