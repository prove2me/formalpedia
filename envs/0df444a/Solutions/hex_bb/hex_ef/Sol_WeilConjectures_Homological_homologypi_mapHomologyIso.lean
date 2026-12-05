-- Prove2me | solution 1 for WeilConjectures.Homological.homologypi_mapHomologyIso
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T03:27:00.755495+00:00
-- url     : https://prove2.me/submissions/63121466-6724-4f90-8cbd-ff67b7f00750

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
# Solution of `WeilConjectures.Homological.homologypi_mapHomologyIso`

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

section ShortComplexSingle

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

/-- Homology projection and the homology comparison of an exact functor -/
@[reassoc]
theorem _root_.solution (S : ShortComplex C) :
    (S.map F).homologyπ ≫ (S.mapHomologyIso F).hom = (S.mapCyclesIso F).hom ≫ F.map S.homologyπ := by
  rw [ShortComplex.LeftHomologyData.mapHomologyIso_eq S.leftHomologyData F,
    ShortComplex.LeftHomologyData.mapCyclesIso_eq S.leftHomologyData F]
  simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Category.assoc]
  erw [ShortComplex.LeftHomologyData.homologyπ_comp_homologyIso_hom_assoc]
  congr 1
  change F.map S.leftHomologyData.π ≫ _ = _
  rw [← F.map_comp, ← F.map_comp, ShortComplex.LeftHomologyData.π_comp_homologyIso_inv]


end ShortComplexSingle

section DerivedSingle

variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
  [HasDerivedCategory A] [HasDerivedCategory B]
  (φ : A ⥤ B) [φ.Additive] [PreservesFiniteLimits φ] [PreservesFiniteColimits φ]


end DerivedSingle

section Plus

variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
  [HasDerivedCategory A] [HasDerivedCategory B]


variable {D : Type*} [Category* D]

end Plus

end WeilConjectures.Homological
end

end
