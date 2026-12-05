-- Prove2me | solution 1 for WeilConjectures.Homological.rightDerivedCompositionNatIso_rfShift
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T21:18:59.763869+00:00
-- url     : https://prove2.me/submissions/b4533843-a593-4531-861c-17532279ee81

import Mathlib
import Theorems.hex_85.hex_6e.Thm_WeilConjectures_PoincareDuality_TraceFK_rightDerivedCompositionNatIso_fac
import Theorems.hex_9b.hex_8e.Thm_WeilConjectures_Homological_mapHomotopyCategoryPlusCompIso_refl_inv_app
import Theorems.hex_d2.hex_4a.Thm_WeilConjectures_Homological_mapHomotopyCategoryPlus_commShiftIso_comp
import Theorems.hex_b4.hex_ac.Thm_WeilConjectures_Homological_rfShift_compat_of_unit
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
# Solution of `WeilConjectures.Homological.rightDerivedCompositionNatIso_rfShift`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory CategoryTheory.Limits
open WeilConjectures.TraceFormula.Additivity (shiftUnit_app rfShift rfShift_fac rfShift_fac_assoc rfShift_naturality)
open WeilConjectures.PoincareDuality.TraceFK (rightDerivedCompositionNatIso rightDerivedCompositionNatIso_fac)

namespace WeilConjectures.Homological

variable {A B C : Type*} [Category* A] [Category* B] [Category* C] [Abelian A] [Abelian B] [Abelian C]
  [HasDerivedCategory A] [HasDerivedCategory B] [HasDerivedCategory C]

open WeilConjectures.Homological (rfShift_compat_of_unit mapHomotopyCategoryPlusCompIso_refl_inv_app mapHomotopyCategoryPlus_commShiftIso_comp)

/-- The composition isomorphism of right derived functors commutes with the shift step -/
theorem _root_.solution [EnoughInjectives A] [EnoughInjectives B] (F : A ⥤ B) (G : B ⥤ C)
    [F.Additive] [G.Additive] [F.PreservesInjectiveObjects] (K : DerivedCategory.Plus A) :
    (rightDerivedCompositionNatIso F G).hom.app (K⟦(1 : ℤ)⟧) ≫
        G.rightDerivedFunctorPlus.map ((rfShift F).app K) ≫ (rfShift G).app (F.rightDerivedFunctorPlus.obj K) =
      (rfShift (F ⋙ G)).app K ≫ ((rightDerivedCompositionNatIso F G).hom.app K)⟦(1 : ℤ)⟧' := by
  let Φ := F.rightDerivedFunctorPlus ⋙ G.rightDerivedFunctorPlus
  let σ : shiftFunctor (DerivedCategory.Plus A) (1 : ℤ) ⋙ Φ ⟶ Φ ⋙ shiftFunctor (DerivedCategory.Plus C) (1 : ℤ) :=
    (Functor.associator _ _ _).inv ≫ Functor.whiskerRight (rfShift F) G.rightDerivedFunctorPlus ≫
      (Functor.associator _ _ _).hom ≫ Functor.whiskerLeft F.rightDerivedFunctorPlus (rfShift G)
  have hσ (L : DerivedCategory.Plus A) : σ.app L =
      G.rightDerivedFunctorPlus.map ((rfShift F).app L) ≫ (rfShift G).app (F.rightDerivedFunctorPlus.obj L) := by
    simp only [σ, NatTrans.comp_app, Functor.associator_inv_app, Functor.associator_hom_app,
      Functor.whiskerRight_app, Functor.whiskerLeft_app, Category.id_comp]
    exact Category.id_comp _
  have hfac (Y : HomotopyCategory.Plus A) :
      (F ⋙ G).rightDerivedFunctorPlusUnit.app Y ≫
        (rightDerivedCompositionNatIso F G).hom.app (DerivedCategory.Plus.Qh.obj Y) =
      G.rightDerivedFunctorPlusUnit.app (F.mapHomotopyCategoryPlus.obj Y) ≫
        G.rightDerivedFunctorPlus.map (F.rightDerivedFunctorPlusUnit.app Y) := by
    rw [rightDerivedCompositionNatIso_fac]
    simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.associator_hom_app,
      Functor.whiskerLeft_app, Functor.associator_inv_app, Category.id_comp, Category.comp_id]
    rw [mapHomotopyCategoryPlusCompIso_refl_inv_app]
    erw [CategoryTheory.Functor.map_id, Category.id_comp]
  have key := rfShift_compat_of_unit (F ⋙ G) Φ σ (rightDerivedCompositionNatIso F G).hom (fun X ↦ by
    rw [reassoc_of% (hfac (X⟦(1 : ℤ)⟧)), hσ, hfac, Functor.map_comp]
    simp only [Φ, Functor.comp_map]
    rw [← G.rightDerivedFunctorPlus.map_comp_assoc, ← G.rightDerivedFunctorPlus.map_comp_assoc]
    erw [← shiftUnit_app, rfShift_fac]
    rw [Functor.commShiftIso_comp_hom_app, G.rightDerivedFunctorPlus.map_comp_assoc,
      G.rightDerivedFunctorPlus.map_comp_assoc]
    erw [rfShift_naturality G (F.rightDerivedFunctorPlusUnit.app X)]
    have hu := G.rightDerivedFunctorPlusUnit.naturality
      ((F.mapHomotopyCategoryPlus.commShiftIso (1 : ℤ)).hom.app X)
    simp only [Functor.comp_map] at hu
    rw [← reassoc_of% hu]
    erw [← reassoc_of% (shiftUnit_app G (F.mapHomotopyCategoryPlus.obj X)), rfShift_fac_assoc]
    rw [Functor.commShiftIso_comp_hom_app, Functor.commShiftIso_comp_hom_app,
      ← mapHomotopyCategoryPlus_commShiftIso_comp, Functor.map_comp]
    simp only [Category.assoc]
    rfl) K
  simpa only [hσ] using key

end WeilConjectures.Homological
end

end
