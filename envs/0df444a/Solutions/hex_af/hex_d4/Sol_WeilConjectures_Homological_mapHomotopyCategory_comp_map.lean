-- Prove2me | solution 1 for WeilConjectures.Homological.mapHomotopyCategory_comp_map
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:47:16.624534+00:00
-- url     : https://prove2.me/submissions/1cbb6bcc-b75c-49b5-976d-280fff5a970b

import Mathlib
import Theorems.hex_9f.hex_5f.Thm_WeilConjectures_Homological_mapHomotopyCategoryCompIso_refl_hom_app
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
# Solution of `WeilConjectures.Homological.mapHomotopyCategory_comp_map`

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

/-- The functor induced by a composite on homotopy categories -/
theorem _root_.solution (P : A ⥤ C) (L : C ⥤ D) [P.Additive] [L.Additive]
    {X Y : HomotopyCategory A (.up ℤ)} (f : X ⟶ Y) :
    (L.mapHomotopyCategory _).map ((P.mapHomotopyCategory _).map f) =
      ((P ⋙ L).mapHomotopyCategory _).map f := by
  have h := (Functor.mapHomotopyCategoryCompIso (Iso.refl (P ⋙ L)) (.up ℤ)).hom.naturality f
  rw [mapHomotopyCategoryCompIso_refl_hom_app, mapHomotopyCategoryCompIso_refl_hom_app] at h
  simpa using h

variable [HasDerivedCategory A] [HasDerivedCategory C] [HasDerivedCategory D] [EnoughInjectives A]
  (P : A ⥤ C) (L : C ⥤ D) [P.Additive] [L.Additive] [PreservesFiniteLimits L]
  [PreservesFiniteColimits L]

end WeilConjectures.Homological
end

end
