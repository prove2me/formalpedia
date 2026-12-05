-- Prove2me | solution 1 for WeilConjectures.Etale.DerivedPushCocycle.mapHomotopyCategoryPlusIso_hom_app_quotient
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:44:11.605699+00:00
-- url     : https://prove2.me/submissions/e4f9b044-21b0-4aaf-8500-b3d0ebd2f77b

import Mathlib
import Theorems.hex_9f.hex_8e.Thm_WeilConjectures_Etale_DerivedPushCocycle_mapHomotopyCategoryPlusCompIso_hom_app_quotient
import Theorems.hex_02.hex_f1.Thm_WeilConjectures_Etale_DerivedPushCocycle_mapHomotopyCategoryPlusCompIso_inv_app_quotient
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
# Solution of `WeilConjectures.Etale.DerivedPushCocycle.mapHomotopyCategoryPlusIso_hom_app_quotient`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits DerivedCategory

namespace WeilConjectures.Etale.DerivedPushCocycle

variable {A B C D : Type*} [Category* A] [Category* B] [Category* C] [Category* D]
  [Abelian A] [Abelian B] [Abelian C] [Abelian D]

/-- An isomorphism of functors acts termwise on $K^+$ -/
theorem _root_.solution {F G : A ⥤ B} [F.Additive] [G.Additive]
    (a : F ≅ G) (L : CochainComplex.Plus A) :
    ((Functor.mapHomotopyCategoryPlusCompIso (Functor.leftUnitor F)).symm ≪≫
        Functor.mapHomotopyCategoryPlusCompIso (Functor.leftUnitor F ≪≫ a)).hom.app
          ((HomotopyCategory.Plus.quotient A).obj L) =
      (HomotopyCategory.Plus.quotient B).map
        (X := F.mapCochainComplexPlus.obj L) (Y := G.mapCochainComplexPlus.obj L)
        (ObjectProperty.homMk ((NatTrans.mapHomologicalComplex a.hom (ComplexShape.up ℤ)).app L.obj)) := by
  rw [Iso.trans_hom, NatTrans.comp_app, Iso.symm_hom, mapHomotopyCategoryPlusCompIso_inv_app_quotient,
    mapHomotopyCategoryPlusCompIso_hom_app_quotient, ← Functor.map_comp]
  congr 1
  ext n
  simp only [ObjectProperty.homMk_hom, ObjectProperty.FullSubcategory.comp_hom, HomologicalComplex.comp_f,
    NatTrans.mapHomologicalComplex_app_f, Functor.mapHomologicalComplexCompIso_hom_app_f,
    Functor.mapHomologicalComplexCompIso_inv_app_f, Iso.trans_hom, NatTrans.comp_app,
    Functor.leftUnitor_inv_app, Functor.leftUnitor_hom_app]
  erw [Category.id_comp, Category.id_comp]

variable [HasDerivedCategory A] [HasDerivedCategory B] [HasDerivedCategory C] [HasDerivedCategory D]

variable [EnoughInjectives A] [EnoughInjectives B]

end WeilConjectures.Etale.DerivedPushCocycle
end

end
