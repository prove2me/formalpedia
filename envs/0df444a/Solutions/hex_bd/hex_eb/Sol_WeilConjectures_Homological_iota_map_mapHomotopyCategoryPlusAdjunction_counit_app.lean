-- Prove2me | solution 1 for WeilConjectures.Homological.iota_map_mapHomotopyCategoryPlusAdjunction_counit_app
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:30:07.939037+00:00
-- url     : https://prove2.me/submissions/1e54c5c5-56e7-4b53-bd4d-135354f50398

import Mathlib
import Definitions.hex_8b.hex_a1.Def_WeilConjectures_Homological_MapHomologicalComplexUnit

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Homological.iota_map_mapHomotopyCategoryPlusAdjunction_counit_app`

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

end Homotopie

section Plus

variable (adj : F ⊣ G)
  [(HomotopyCategory.quotient C (ComplexShape.up ℤ)).IsLocalization
    (HomologicalComplex.homotopyEquivalences C (ComplexShape.up ℤ))]
  [(HomotopyCategory.quotient D (ComplexShape.up ℤ)).IsLocalization
    (HomologicalComplex.homotopyEquivalences D (ComplexShape.up ℤ))]

/-- The counit on bounded below homotopy categories is the counit on homotopy categories -/
theorem _root_.solution (Y : HomotopyCategory.Plus D) :
    (HomotopyCategory.Plus.ι D).map ((mapHomotopyCategoryPlusAdjunction adj).counit.app Y) =
      (mapHomotopyCategoryAdjunction adj (ComplexShape.up ℤ)).counit.app
        ((HomotopyCategory.Plus.ι D).obj Y) := by
  refine (Adjunction.map_restrictFullyFaithful_counit_app
    (mapHomotopyCategoryAdjunction adj (ComplexShape.up ℤ))
    (HomotopyCategory.Plus.fullyFaithfulι C) (HomotopyCategory.Plus.fullyFaithfulι D)
    (L := F.mapHomotopyCategoryPlus) (R := G.mapHomotopyCategoryPlus)
    (Iso.refl _) (Iso.refl _) Y).trans ?_
  simp only [Iso.refl_inv, NatTrans.id_app]
  erw [CategoryTheory.Functor.map_id, Category.id_comp, Category.id_comp]

end Plus

end WeilConjectures.Homological
end

end
