-- Prove2me | solution 1 for WeilConjectures.Homological.mateEquiv_symm_mapHomotopyCategoryPlusExchange_app_quotient
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T07:54:00.348525+00:00
-- url     : https://prove2.me/submissions/84fab465-44ee-49b3-95e3-5ff38fd876e4

import Mathlib
import Definitions.hex_c2.hex_17.Def_WeilConjectures_Etale_MapHomotopyCategoryPlusExchange
import Theorems.hex_9f.hex_8e.Thm_WeilConjectures_Etale_DerivedPushCocycle_mapHomotopyCategoryPlusCompIso_hom_app_quotient
import Theorems.hex_02.hex_f1.Thm_WeilConjectures_Etale_DerivedPushCocycle_mapHomotopyCategoryPlusCompIso_inv_app_quotient
import Theorems.hex_c0.hex_ec.Thm_WeilConjectures_Etale_DerivedPushCocycle_mapHomotopyCategoryPlus_map_quotient
import Theorems.hex_cf.hex_0e.Thm_WeilConjectures_Homological_mapHomotopyCategoryPlusAdjunction_counit_app_quotient
import Theorems.hex_f0.hex_40.Thm_WeilConjectures_Homological_mapHomotopyCategoryPlusAdjunction_unit_app_quotient
import Theorems.hex_39.hex_95.Thm_WeilConjectures_Homological_mateEquiv_symm_app

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Homological.mateEquiv_symm_mapHomotopyCategoryPlusExchange_app_quotient`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits DerivedCategory
open AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.Etale.DerivedPushCocycle

namespace WeilConjectures.Homological

section MateComponent

variable {C D E F : Type*} [Category* C] [Category* D] [Category* E] [Category* F]
  {G : C ⥤ E} {H : D ⥤ F} {L₁ : C ⥤ D} {R₁ : D ⥤ C} {L₂ : E ⥤ F} {R₂ : F ⥤ E}
  (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂)

end MateComponent

section DerivedMate

variable {HY HY' HX HX' DY DY' DX DX' : Type*}
  [Category* HY]
  [Category* HY']
  [Category* HX]
  [Category* HX']
  [Category* DY]
  [Category* DY']
  [Category* DX]
  [Category* DX']
  {Rf : DY ⥤ DX}
  {Rf' : DY' ⥤ DX'}
  {Lg : DX ⥤ DX'}
  {Rg : DX' ⥤ DX}
  {Rg' : DY' ⥤ DY}
  (A : Lg ⊣ Rg)
  (E : Rg' ⋙ Rf ⟶ Rf' ⋙ Rg)

end DerivedMate

section EchangeDerive

variable {A B B' C : Type*} [Category* A] [Category* B] [Category* B'] [Category* C]
  [Abelian A] [Abelian B] [Abelian B'] [Abelian C]
  {F : A ⥤ B} {G : B ⥤ C} {F' : A ⥤ B'} {G' : B' ⥤ C}
  [F.Additive] [G.Additive] [F'.Additive] [G'.Additive]
  [HasDerivedCategory A] [HasDerivedCategory B] [HasDerivedCategory B']
  [HasDerivedCategory C] [EnoughInjectives A] [EnoughInjectives B] [EnoughInjectives B']
  [F.PreservesInjectiveObjects] [F'.PreservesInjectiveObjects]

end EchangeDerive

section Quotient

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  {F : C ⥤ D} {G : D ⥤ C} [F.Additive] [G.Additive]

end Quotient

section MateQuotient

variable {A B C D : Type*} [Category* A] [Category* B] [Category* C] [Category* D]
  [Abelian A] [Abelian B] [Abelian C] [Abelian D]
  {L₁ : A ⥤ B} {R₁ : B ⥤ A} {L₂ : C ⥤ D} {R₂ : D ⥤ C} {G : A ⥤ C} {H : B ⥤ D}
  [L₁.Additive] [R₁.Additive] [L₂.Additive] [R₂.Additive] [G.Additive] [H.Additive]

/-- The mate of an exchange on bounded below homotopy categories is computed termwise -/
theorem _root_.solution
    (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂) (ε : R₁ ⋙ G ≅ H ⋙ R₂) (L : CochainComplex.Plus A) :
    ((mateEquiv (mapHomotopyCategoryPlusAdjunction adj₁)
          (mapHomotopyCategoryPlusAdjunction adj₂)).symm
        (mapHomotopyCategoryPlusExchange ε)).app ((HomotopyCategory.Plus.quotient A).obj L) =
      (HomotopyCategory.Plus.quotient D).map
        (X := L₂.mapCochainComplexPlus.obj (G.mapCochainComplexPlus.obj L))
        (Y := H.mapCochainComplexPlus.obj (L₁.mapCochainComplexPlus.obj L))
        (ObjectProperty.homMk ((NatTrans.mapHomologicalComplex
          ((mateEquiv adj₁ adj₂).symm ε.hom) (ComplexShape.up ℤ)).app L.obj)) := by
  rw [mateEquiv_symm_app, mapHomotopyCategoryPlusAdjunction_unit_app_quotient]
  erw [mapHomotopyCategoryPlusAdjunction_counit_app_quotient adj₂
    (H.mapCochainComplexPlus.obj (L₁.mapCochainComplexPlus.obj L))]
  simp only [mapHomotopyCategoryPlusExchange, NatTrans.comp_app]
  erw [mapHomotopyCategoryPlusCompIso_hom_app_quotient ε (L₁.mapCochainComplexPlus.obj L),
    mapHomotopyCategoryPlusCompIso_inv_app_quotient (Iso.refl (H ⋙ R₂))
      (L₁.mapCochainComplexPlus.obj L)]
  simp only [mapHomotopyCategoryPlus_map_quotient, ← CategoryTheory.Functor.map_comp]
  congr 1
  ext n
  simp
  erw [CategoryTheory.Functor.map_id]
  repeat erw [Category.id_comp]
  erw [Category.comp_id]
  rfl

end MateQuotient

end WeilConjectures.Homological
end

end
