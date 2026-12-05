-- Prove2me | solution 1 for WeilConjectures.Homological.singleMapHomologicalComplex_shift
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T03:27:12.761693+00:00
-- url     : https://prove2.me/submissions/0366c2f5-8cd5-412f-8b62-5e3036928984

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
# Solution of `WeilConjectures.Homological.singleMapHomologicalComplex_shift`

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


omit [PreservesFiniteLimits F] [PreservesFiniteColimits F] in

/-- $F(X[-a])\cong(FX)[-a]$ on complexes commutes with shifts -/
theorem _root_.solution (n a a' : ℤ) (h : n + a = a') (X : A) :
    (F.mapHomologicalComplex (.up ℤ)).map
        (((CochainComplex.singleFunctors A).shiftIso n a a' h).hom.app X) ≫
      (HomologicalComplex.singleMapHomologicalComplex F (.up ℤ) a).hom.app X =
    ((F.mapHomologicalComplex (.up ℤ)).commShiftIso n).hom.app
        ((HomologicalComplex.single A (.up ℤ) a').obj X) ≫
      ((HomologicalComplex.singleMapHomologicalComplex F (.up ℤ) a').hom.app X)⟦n⟧' ≫
      ((CochainComplex.singleFunctors B).shiftIso n a a' h).hom.app (F.obj X) := by
  ext i
  by_cases hi : i = a
  · subst hi
    obtain rfl : a' = i + n := by lia
    simp [CochainComplex.singleFunctors, HomologicalComplex.singleMapHomologicalComplex,
      eqToHom_map]
  · exact (HomologicalComplex.isZero_single_obj_X _ _ _ _ hi).eq_of_tgt _ _

end Complexes

section Derived

variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
  [HasDerivedCategory A] [HasDerivedCategory B]


end Derived

section Plus

variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
  [HasDerivedCategory A] [HasDerivedCategory B]


end Plus

end WeilConjectures.Homological
end

end
