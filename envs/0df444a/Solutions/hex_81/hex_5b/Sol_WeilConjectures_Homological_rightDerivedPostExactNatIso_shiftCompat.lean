-- Prove2me | solution 1 for WeilConjectures.Homological.rightDerivedPostExactNatIso_shiftCompat
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T07:38:44.67693+00:00
-- url     : https://prove2.me/submissions/e95e225a-0fb7-4de4-96e2-c000290e7fd2

import Mathlib
import Theorems.hex_f2.hex_9d.Thm_WeilConjectures_Homological_ShiftStep_Compat_trans
import Theorems.hex_ce.hex_25.Thm_WeilConjectures_Homological_ShiftStep_Compat_whiskerLeft
import Theorems.hex_76.hex_c4.Thm_WeilConjectures_Homological_ShiftStep_comp_app
import Theorems.hex_9b.hex_8e.Thm_WeilConjectures_Homological_mapHomotopyCategoryPlusCompIso_refl_inv_app
import Theorems.hex_d2.hex_4a.Thm_WeilConjectures_Homological_mapHomotopyCategoryPlus_commShiftIso_comp
import Theorems.hex_b4.hex_ac.Thm_WeilConjectures_Homological_rfShift_compat_of_unit
import Theorems.hex_ce.hex_ee.Thm_WeilConjectures_Homological_rightDerivedExactNatIso_shiftCompat

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Homological.rightDerivedPostExactNatIso_shiftCompat`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory CategoryTheory.Limits
open WeilConjectures.TraceFormula.Additivity (shiftUnit_app rfShift rfShift_fac rfShift_fac_assoc rfShift_naturality pullPlus)
open WeilConjectures.PoincareDuality.TraceFK (rightDerivedCompositionNatIsoOfUnits rightDerivedPostExactNatIso)

namespace WeilConjectures.Homological

variable {A B C : Type*} [Category* A] [Category* B] [Category* C] [Abelian A] [Abelian B] [Abelian C]
  [HasDerivedCategory A] [HasDerivedCategory B] [HasDerivedCategory C] [EnoughInjectives A] [EnoughInjectives B]

open WeilConjectures.Homological (rfShift_compat_of_unit mapHomotopyCategoryPlusCompIso_refl_inv_app mapHomotopyCategoryPlus_commShiftIso_comp)

open private WeilConjectures.PoincareDuality.TraceFK.composeDerivedHom WeilConjectures.PoincareDuality.TraceFK.composeDerivedHom_fac WeilConjectures.PoincareDuality.TraceFK.composeDerivedUnit from Definitions.hex_f7.hex_61.Def_WeilConjectures_PoincareDuality_TraceFKDerivedComposeNat

private theorem shp3_ofUnits (F : A ⥤ B) (G : B ⥤ C) [F.Additive] [G.Additive]
    (hG : ∀ I : HomotopyCategory.Plus (InjectiveObject A),
      IsIso (G.rightDerivedFunctorPlusUnit.app
        (F.mapHomotopyCategoryPlus.obj ((InjectiveObject.ι A).mapHomotopyCategoryPlus.obj I))))
    (K : DerivedCategory.Plus A) :
    (rightDerivedCompositionNatIsoOfUnits F G hG).hom.app (K⟦(1 : ℤ)⟧) ≫
        G.rightDerivedFunctorPlus.map ((rfShift F).app K) ≫ (rfShift G).app (F.rightDerivedFunctorPlus.obj K) =
      (rfShift (F ⋙ G)).app K ≫ ((rightDerivedCompositionNatIsoOfUnits F G hG).hom.app K)⟦(1 : ℤ)⟧' := by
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
        (rightDerivedCompositionNatIsoOfUnits F G hG).hom.app (DerivedCategory.Plus.Qh.obj Y) =
      G.rightDerivedFunctorPlusUnit.app (F.mapHomotopyCategoryPlus.obj Y) ≫
        G.rightDerivedFunctorPlus.map (F.rightDerivedFunctorPlusUnit.app Y) := by
    change (F ⋙ G).rightDerivedFunctorPlusUnit.app Y ≫
      (WeilConjectures.PoincareDuality.TraceFK.composeDerivedHom F G).app (DerivedCategory.Plus.Qh.obj Y) = _
    rw [WeilConjectures.PoincareDuality.TraceFK.composeDerivedHom_fac]
    simp only [WeilConjectures.PoincareDuality.TraceFK.composeDerivedUnit, NatTrans.comp_app, Functor.whiskerRight_app, Functor.associator_hom_app,
      Functor.whiskerLeft_app, Functor.associator_inv_app, Category.id_comp, Category.comp_id]
    rw [mapHomotopyCategoryPlusCompIso_refl_inv_app]
    erw [CategoryTheory.Functor.map_id, Category.id_comp]
  have key := rfShift_compat_of_unit (F ⋙ G) Φ σ (rightDerivedCompositionNatIsoOfUnits F G hG).hom (fun X ↦ by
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

open WeilConjectures.Homological (rfShift_compat_of_unit mapHomotopyCategoryPlusCompIso_refl_inv_app mapHomotopyCategoryPlus_commShiftIso_comp)

/-- The isomorphism $R(G\circ F)\cong G^+\circ RF$ for an exact $G$ is compatible with the shift step -/
theorem _root_.solution (F : A ⥤ B) (G : B ⥤ C) [F.Additive] [G.Additive]
    [PreservesFiniteLimits G] [PreservesFiniteColimits G] :
    ShiftStep.Compat (rfShift (F ⋙ G)) (ShiftStep.comp (rfShift F) (ShiftStep.ofCommShift (pullPlus G)))
      (rightDerivedPostExactNatIso F G).hom := by
  have h1 : ShiftStep.Compat (rfShift (F ⋙ G)) (ShiftStep.comp (rfShift F) (rfShift G))
      (rightDerivedCompositionNatIsoOfUnits F G (fun _ ↦
        WeilConjectures.TraceFormula.Glue.isIso_rightDerivedFunctorPlusUnit_of_exact G _)).hom := by
    intro K
    rw [ShiftStep.comp_app]
    exact shp3_ofUnits F G _ K
  have h2 := ShiftStep.Compat.whiskerLeft (rfShift F) (rightDerivedExactNatIso_shiftCompat G)
  exact ShiftStep.Compat.trans h1 h2

end WeilConjectures.Homological
end

end
