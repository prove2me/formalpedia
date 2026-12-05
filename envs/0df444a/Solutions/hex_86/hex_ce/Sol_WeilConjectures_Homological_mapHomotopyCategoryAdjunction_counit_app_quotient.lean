-- Prove2me | solution 1 for WeilConjectures.Homological.mapHomotopyCategoryAdjunction_counit_app_quotient
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:30:12.39703+00:00
-- url     : https://prove2.me/submissions/af9374c2-0bc4-439e-b58d-2c0fcd141c19

import Mathlib
import Definitions.hex_8b.hex_a1.Def_WeilConjectures_Homological_MapHomologicalComplexUnit

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Homological.mapHomotopyCategoryAdjunction_counit_app_quotient`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace WeilConjectures.Homological

variable {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]
  {F : C ⥤ D} {G : D ⥤ C} [F.Additive] [G.Additive] {ι : Type*}

section Homotopie

variable (adj : F ⊣ G) (c : ComplexShape ι)
  [(HomotopyCategory.quotient C c).IsLocalization (HomologicalComplex.homotopyEquivalences C c)]
  [(HomotopyCategory.quotient D c).IsLocalization (HomologicalComplex.homotopyEquivalences D c)]

/-- The counit on homotopy categories, on the image of a complex -/
theorem _root_.solution (L : HomologicalComplex D c) :
    (mapHomotopyCategoryAdjunction adj c).counit.app ((HomotopyCategory.quotient D c).obj L) =
      (F.mapHomotopyCategory c).map ((G.mapHomotopyCategoryFactors c).hom.app L) ≫
        (F.mapHomotopyCategoryFactors c).hom.app ((G.mapHomologicalComplex c).obj L) ≫
          (HomotopyCategory.quotient D c).map ((mapHomologicalComplexCounit adj c).app L) := by
  let := mapHomotopyCategoryCatCommSq F c
  let := mapHomotopyCategoryCatCommSq G c
  exact Adjunction.localization_counit_app (mapHomologicalComplexAdjunction adj c)
    (HomotopyCategory.quotient C c) (HomologicalComplex.homotopyEquivalences C c)
    (HomotopyCategory.quotient D c) (HomologicalComplex.homotopyEquivalences D c)
    (F.mapHomotopyCategory c) (G.mapHomotopyCategory c) L

end Homotopie

section Plus

variable (adj : F ⊣ G)
  [(HomotopyCategory.quotient C (ComplexShape.up ℤ)).IsLocalization
    (HomologicalComplex.homotopyEquivalences C (ComplexShape.up ℤ))]
  [(HomotopyCategory.quotient D (ComplexShape.up ℤ)).IsLocalization
    (HomologicalComplex.homotopyEquivalences D (ComplexShape.up ℤ))]

end Plus

end WeilConjectures.Homological
end

end
