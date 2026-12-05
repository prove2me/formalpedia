-- Prove2me | solution 1 for WeilConjectures.Etale.DerivedPushCocycle.rightDerivedCompositionNatIso_naturality_left
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T07:38:38.347248+00:00
-- url     : https://prove2.me/submissions/bdc875c8-ca3b-47d1-a860-d3fa04837b2e

import Mathlib
import Theorems.hex_02.hex_f1.Thm_WeilConjectures_Etale_DerivedPushCocycle_mapHomotopyCategoryPlusCompIso_inv_app_quotient
import Theorems.hex_48.hex_c3.Thm_WeilConjectures_Etale_DerivedPushCocycle_mapHomotopyCategoryPlusIso_hom_app_quotient
import Theorems.hex_c0.hex_ec.Thm_WeilConjectures_Etale_DerivedPushCocycle_mapHomotopyCategoryPlus_map_quotient
import Theorems.hex_61.hex_c4.Thm_WeilConjectures_Etale_DerivedPushCocycle_qh_quotient_map_congr
import Theorems.hex_e0.hex_90.Thm_WeilConjectures_Etale_DerivedPushCocycle_rightDerivedCompositionNatIso_fac_app
import Theorems.hex_e3.hex_e4.Thm_WeilConjectures_Etale_DerivedPushCocycle_rightDerivedOfNatIso_fac_app

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.DerivedPushCocycle.rightDerivedCompositionNatIso_naturality_left`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits DerivedCategory
open WeilConjectures.PoincareDuality.TraceFK

namespace WeilConjectures.Etale.DerivedPushCocycle

variable {A B C D : Type*} [Category* A] [Category* B] [Category* C] [Category* D]
  [Abelian A] [Abelian B] [Abelian C] [Abelian D]

variable [HasDerivedCategory A] [HasDerivedCategory B] [HasDerivedCategory C] [HasDerivedCategory D]

variable [EnoughInjectives A] [EnoughInjectives B]

/-- Naturality of the composition isomorphism of right derived functors in the first functor -/
@[reassoc]
theorem _root_.solution {F F' : A ⥤ B} (G : B ⥤ C)
    [F.Additive] [F'.Additive] [G.Additive] [F.PreservesInjectiveObjects]
    [F'.PreservesInjectiveObjects] (a : F ≅ F') :
    (rightDerivedOfNatIso (Functor.isoWhiskerRight a G)).hom ≫
        (rightDerivedCompositionNatIso F' G).hom =
      (rightDerivedCompositionNatIso F G).hom ≫
        Functor.whiskerRight (rightDerivedOfNatIso a).hom G.rightDerivedFunctorPlus := by
  apply Functor.rightDerived_ext (F ⋙ G).rightDerivedFunctorPlus (F ⋙ G).rightDerivedFunctorPlusUnit (HomotopyCategory.Plus.quasiIso A)
  refine NatTrans.ext (funext fun K => ?_)
  obtain ⟨L, rfl⟩ := HomotopyCategory.Plus.quotient_obj_surjective K
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app]
  rw [rightDerivedOfNatIso_fac_app_assoc (Functor.isoWhiskerRight a G),
    rightDerivedCompositionNatIso_fac_app F' G, rightDerivedCompositionNatIso_fac_app_assoc F G,
    ← G.rightDerivedFunctorPlus.map_comp, rightDerivedOfNatIso_fac_app a,
    G.rightDerivedFunctorPlus.map_comp]
  have hn := G.rightDerivedFunctorPlusUnit.naturality
    (((Functor.mapHomotopyCategoryPlusCompIso (Functor.leftUnitor F)).symm ≪≫
      Functor.mapHomotopyCategoryPlusCompIso (Functor.leftUnitor F ≪≫ a)).hom.app
        ((HomotopyCategory.Plus.quotient A).obj L))
  dsimp only [Functor.comp_map, Functor.comp_obj] at hn
  rw [← reassoc_of% hn]
  simp only [mapHomotopyCategoryPlusIso_hom_app_quotient, mapHomotopyCategoryPlusCompIso_inv_app_quotient,
    mapHomotopyCategoryPlus_map_quotient,
    ← CategoryTheory.Functor.map_comp_assoc, ← CategoryTheory.Functor.map_comp]
  refine qh_quotient_map_congr ?_ _
  ext n
  simp
  try erw [Category.comp_id, Category.id_comp]
  try erw [CategoryTheory.Functor.map_id]
  try rfl

end WeilConjectures.Etale.DerivedPushCocycle
end

end
