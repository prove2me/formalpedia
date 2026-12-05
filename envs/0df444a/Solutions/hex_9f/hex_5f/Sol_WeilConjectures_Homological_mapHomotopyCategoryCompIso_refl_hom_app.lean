-- Prove2me | solution 1 for WeilConjectures.Homological.mapHomotopyCategoryCompIso_refl_hom_app
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:30:14.74524+00:00
-- url     : https://prove2.me/submissions/e22894a7-6c33-4b80-93ce-64142096babb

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
# Solution of `WeilConjectures.Homological.mapHomotopyCategoryCompIso_refl_hom_app`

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

variable {A C D : Type*} [Category* A] [Category* C] [Category* D] [Abelian A] [Abelian C] [Abelian D]

/-- The identity composition isomorphism on homotopy categories is the identity -/
theorem _root_.solution (P : A ⥤ C) (L : C ⥤ D) [P.Additive]
    [L.Additive] (X : HomotopyCategory A (.up ℤ)) :
    (Functor.mapHomotopyCategoryCompIso (Iso.refl (P ⋙ L)) (.up ℤ)).hom.app X = 𝟙 _ := by
  obtain ⟨Y, rfl⟩ := HomotopyCategory.quotient_obj_surjective X
  have h0 : (Functor.mapHomologicalComplexCompIso (Iso.refl (P ⋙ L)) (.up ℤ)).hom.app Y = 𝟙 _ := by
    ext n; simp; rfl
  exact (congrArg (HomotopyCategory.quotient D (.up ℤ)).map h0).trans
    (CategoryTheory.Functor.map_id _ _)

variable [HasDerivedCategory A] [HasDerivedCategory C] [HasDerivedCategory D] [EnoughInjectives A]
  (P : A ⥤ C) (L : C ⥤ D) [P.Additive] [L.Additive] [PreservesFiniteLimits L]
  [PreservesFiniteColimits L]

end WeilConjectures.Homological
end

end
