-- Prove2me | solution 1 for WeilConjectures.Etale.shriekIdPlus_hom_app_quotient
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T10:50:39.191418+00:00
-- url     : https://prove2.me/submissions/8d311376-3326-4284-9f61-31d280f82834

import Mathlib
import Definitions.hex_4f.hex_25.Def_WeilConjectures_Etale_ShriekBaseChangePlusIdDefs
import Theorems.hex_c8.hex_2d.Thm_WeilConjectures_PoincareDuality_TraceFK_rightDerivedExactNatIso_unit
import Theorems.hex_48.hex_c3.Thm_WeilConjectures_Etale_DerivedPushCocycle_mapHomotopyCategoryPlusIso_hom_app_quotient
import Theorems.hex_e3.hex_e4.Thm_WeilConjectures_Etale_DerivedPushCocycle_rightDerivedOfNatIso_fac_app
import Theorems.hex_5e.hex_6f.Thm_WeilConjectures_Homological_pullFactors_id_hom_app

attribute [local instance] WeilConjectures.Etale.o3bc5gaShriekLimits

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.shriekIdPlus_hom_app_quotient`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

open WeilConjectures.TraceFormula.Additivity (pullFactors)
open WeilConjectures.PoincareDuality.TraceFK (rightDerivedExactNatIso rightDerivedExactNatIso_unit)
open WeilConjectures.Etale.DerivedPushCocycle (rightDerivedOfNatIso_fac_app mapHomotopyCategoryPlusIso_hom_app_quotient)
open WeilConjectures.Homological (pullFactors_id_hom_app)

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WeilConjectures.Etale

section Lecture

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

/-- The identification $(1_X)_!\cong\mathrm{id}$ on $D^+$ on the image of a complex -/
theorem _root_.solution {X : Scheme.{0}}
    (L : CochainComplex.Plus (SmallEtaleAbelianSheaf X)) :
    (shriekIdPlus X).hom.app (DerivedCategory.Plus.Qh.obj ((HomotopyCategory.Plus.quotient _).obj L)) =
      (pullFactors (shriek (𝟙 X))).hom.app ((HomotopyCategory.Plus.quotient _).obj L) ≫
        DerivedCategory.Plus.Qh.map ((HomotopyCategory.Plus.quotient _).map
          (X := (shriek (𝟙 X)).mapCochainComplexPlus.obj L) (Y := L)
          (ObjectProperty.homMk ((NatTrans.mapHomologicalComplex (shriekIdIso X).hom
            (ComplexShape.up ℤ)).app L.obj))) := by
  let J := (HomotopyCategory.Plus.quotient (SmallEtaleAbelianSheaf X)).obj L
  have u1 := rightDerivedExactNatIso_unit (shriek (𝟙 X)) J
  have u2 := rightDerivedExactNatIso_unit (𝟭 (SmallEtaleAbelianSheaf X)) J
  have f1 := rightDerivedOfNatIso_fac_app (shriekIdIso X) J
  rw [mapHomotopyCategoryPlusIso_hom_app_quotient] at f1
  have i1 : (rightDerivedExactNatIso (shriek (𝟙 X))).inv.app (DerivedCategory.Plus.Qh.obj J) =
      (pullFactors (shriek (𝟙 X))).hom.app J ≫ (shriek (𝟙 X)).rightDerivedFunctorPlusUnit.app J := by
    rw [← cancel_mono ((rightDerivedExactNatIso (shriek (𝟙 X))).hom.app (DerivedCategory.Plus.Qh.obj J)),
      Iso.inv_hom_id_app, Category.assoc, u1, Iso.hom_inv_id_app]
    rfl
  simp only [shriekIdPlus, Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app]
  rw [i1, Category.assoc, reassoc_of% f1, reassoc_of% u2]
  erw [← pullFactors_id_hom_app, Iso.inv_hom_id_app, Category.comp_id]

end Lecture

end WeilConjectures.Etale
end

end
