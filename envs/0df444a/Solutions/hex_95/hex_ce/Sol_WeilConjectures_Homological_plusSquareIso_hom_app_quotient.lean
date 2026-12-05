-- Prove2me | solution 1 for WeilConjectures.Homological.plusSquareIso_hom_app_quotient
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T08:06:37.788147+00:00
-- url     : https://prove2.me/submissions/885e8049-a368-430e-bc53-fd8888aa9356

import Mathlib
import Definitions.hex_48.hex_6a.Def_WeilConjectures_Homological_PlusSquareIso
import Theorems.hex_5e.hex_ea.Thm_WeilConjectures_Homological_derivedSquareIso_hom_Q

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Homological.plusSquareIso_hom_app_quotient`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits
open WeilConjectures.TraceFormula.Additivity (pullPlus pullFactors ι_map_pullQIso plusQIso_naturality)
open WeilConjectures.TraceFormula.Proj (plusQIso)

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WeilConjectures.Homological

section Lecture

variable {C C' : Type*} [Category* C] [Category* C'] [Abelian C] [Abelian C']
  [HasDerivedCategory C] [HasDerivedCategory C'] (P : C ⥤ C') [P.Additive]
  [PreservesFiniteLimits P] [PreservesFiniteColimits P]

private lemma ι_map_pullPlus_map {K L : DerivedCategory.Plus C} (f : K ⟶ L) :
    DerivedCategory.Plus.ι.map ((pullPlus P).map f) =
      P.mapDerivedCategory.map (DerivedCategory.Plus.ι.map f) := rfl

private lemma ι_map_pullFactors_hom (L : CochainComplex.Plus C) :
    DerivedCategory.Plus.ι.map ((pullFactors P).hom.app ((HomotopyCategory.Plus.quotient C).obj L)) =
      P.mapDerivedCategory.map (plusQIso L).hom ≫ P.mapDerivedCategoryFactors.hom.app L.obj ≫
        (plusQIso (P.mapCochainComplexPlus.obj L)).inv :=
  ι_map_pullQIso P L

private lemma ι_map_pullFactors_inv (L : CochainComplex.Plus C) :
    DerivedCategory.Plus.ι.map ((pullFactors P).inv.app ((HomotopyCategory.Plus.quotient C).obj L)) =
      (plusQIso (P.mapCochainComplexPlus.obj L)).hom ≫ P.mapDerivedCategoryFactors.inv.app L.obj ≫
        P.mapDerivedCategory.map (plusQIso L).inv := by
  rw [← cancel_epi (DerivedCategory.Plus.ι.map
    ((pullFactors P).hom.app ((HomotopyCategory.Plus.quotient C).obj L))),
    ← Functor.map_comp, Iso.hom_inv_id_app, CategoryTheory.Functor.map_id, ι_map_pullFactors_hom]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id_app_assoc]
  rw [← CategoryTheory.Functor.map_comp, Iso.hom_inv_id, CategoryTheory.Functor.map_id]
  rfl

omit [HasDerivedCategory C'] in
private lemma ι_map_Qh_quotient_map {L L' : CochainComplex.Plus C} (φ : L ⟶ L') :
    DerivedCategory.Plus.ι.map
        (DerivedCategory.Plus.Qh.map ((HomotopyCategory.Plus.quotient C).map φ)) =
      (plusQIso L).hom ≫ DerivedCategory.Q.map φ.hom ≫ (plusQIso L').inv := by
  rw [← cancel_mono (plusQIso L').hom, Category.assoc, Category.assoc, Iso.inv_hom_id,
    Category.comp_id]
  exact plusQIso_naturality φ

end Lecture

section Carre

variable {A B C D : Type*} [Category* A] [Category* B] [Category* C] [Category* D]
  [Abelian A] [Abelian B] [Abelian C] [Abelian D]
  [HasDerivedCategory A] [HasDerivedCategory B] [HasDerivedCategory C] [HasDerivedCategory D]
  {F₁ : A ⥤ B} {F₂ : B ⥤ D} {F₃ : A ⥤ C} {F₄ : C ⥤ D}
  [F₁.Additive] [F₂.Additive] [F₃.Additive] [F₄.Additive]
  [PreservesFiniteLimits F₁] [PreservesFiniteColimits F₁]
  [PreservesFiniteLimits F₂] [PreservesFiniteColimits F₂]
  [PreservesFiniteLimits F₃] [PreservesFiniteColimits F₃]
  [PreservesFiniteLimits F₄] [PreservesFiniteColimits F₄]

private lemma ι_map_plusSquareIso (α : F₁ ⋙ F₂ ≅ F₃ ⋙ F₄) (X : DerivedCategory.Plus A) :
    DerivedCategory.Plus.ι.map ((plusSquareIso α).hom.app X) =
      (derivedSquareIso α).hom.app (DerivedCategory.Plus.ι.obj X) :=
  congr_app (((ObjectProperty.fullyFaithfulι _).whiskeringRight _).map_preimage
    (X := pullPlus F₁ ⋙ pullPlus F₂) (Y := pullPlus F₃ ⋙ pullPlus F₄)
    (Functor.isoWhiskerLeft DerivedCategory.Plus.ι (derivedSquareIso α)).hom) X

/-- The square isomorphism on $D^+$ on the image of a complex -/
theorem _root_.solution (α : F₁ ⋙ F₂ ≅ F₃ ⋙ F₄) (L : CochainComplex.Plus A) :
    (pullPlus F₂).map ((pullFactors F₁).inv.app ((HomotopyCategory.Plus.quotient A).obj L)) ≫
        (plusSquareIso α).hom.app
          (DerivedCategory.Plus.Qh.obj ((HomotopyCategory.Plus.quotient A).obj L)) =
      (pullFactors F₂).hom.app
          ((HomotopyCategory.Plus.quotient B).obj (F₁.mapCochainComplexPlus.obj L)) ≫
        DerivedCategory.Plus.Qh.map ((HomotopyCategory.Plus.quotient D).map
          (X := F₂.mapCochainComplexPlus.obj (F₁.mapCochainComplexPlus.obj L))
          (Y := F₄.mapCochainComplexPlus.obj (F₃.mapCochainComplexPlus.obj L))
          (ObjectProperty.homMk ((NatTrans.mapHomologicalComplex α.hom (ComplexShape.up ℤ)).app
            L.obj))) ≫
        (pullFactors F₄).inv.app
          ((HomotopyCategory.Plus.quotient C).obj (F₃.mapCochainComplexPlus.obj L)) ≫
        (pullPlus F₄).map ((pullFactors F₃).inv.app ((HomotopyCategory.Plus.quotient A).obj L)) := by
  apply DerivedCategory.Plus.ι.map_injective
  have hn := (derivedSquareIso α).hom.naturality (plusQIso L).hom
  have hQ := derivedSquareIso_hom_Q α L.obj
  have hm : (Functor.mapHomologicalComplexCompIso (Iso.refl (F₁ ⋙ F₂)) (ComplexShape.up ℤ)).hom.app
        L.obj ≫ (NatIso.mapHomologicalComplex α (ComplexShape.up ℤ)).hom.app L.obj ≫
        (Functor.mapHomologicalComplexCompIso (Iso.refl (F₃ ⋙ F₄)) (ComplexShape.up ℤ)).inv.app
          L.obj =
      (ObjectProperty.homMk (P := CochainComplex.plus D)
        (X := F₂.mapCochainComplexPlus.obj (F₁.mapCochainComplexPlus.obj L))
        (Y := F₄.mapCochainComplexPlus.obj (F₃.mapCochainComplexPlus.obj L))
        ((NatTrans.mapHomologicalComplex α.hom (ComplexShape.up ℤ)).app L.obj)).hom := by
    ext n
    simp
    erw [Category.id_comp, Category.comp_id]
  have hn' : (derivedSquareIso α).hom.app
        (DerivedCategory.Plus.ι.obj (DerivedCategory.Plus.Q.obj L)) =
      F₂.mapDerivedCategory.map (F₁.mapDerivedCategory.map (plusQIso L).hom) ≫
        (derivedSquareIso α).hom.app (DerivedCategory.Q.obj L.obj) ≫
          F₄.mapDerivedCategory.map (F₃.mapDerivedCategory.map (plusQIso L).inv) := by
    simp only [Functor.comp_map] at hn
    rw [reassoc_of% hn, ← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp,
      Iso.hom_inv_id, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
      Category.comp_id]
  rw [hm] at hQ
  simp only [Functor.map_comp, ι_map_pullPlus_map, ι_map_plusSquareIso, ι_map_pullFactors_inv,
    ι_map_pullFactors_hom, ι_map_Qh_quotient_map]
  erw [hn', hQ]
  have c1 : F₂.mapDerivedCategory.map (F₁.mapDerivedCategory.map (plusQIso L).inv) ≫
      F₂.mapDerivedCategory.map (F₁.mapDerivedCategory.map (plusQIso L).hom) = 𝟙 _ := by
    simp only [← CategoryTheory.Functor.map_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id]
  have c2 : F₂.mapDerivedCategory.map (F₁.mapDerivedCategoryFactors.inv.app L.obj) ≫
      F₂.mapDerivedCategory.map (F₁.mapDerivedCategoryFactors.hom.app L.obj) = 𝟙 _ := by
    simp only [← CategoryTheory.Functor.map_comp, Iso.inv_hom_id_app, CategoryTheory.Functor.map_id]
  have c3 : F₄.mapDerivedCategory.map (plusQIso (F₃.mapCochainComplexPlus.obj L)).inv ≫
      F₄.mapDerivedCategory.map (plusQIso (F₃.mapCochainComplexPlus.obj L)).hom = 𝟙 _ := by
    simp only [← CategoryTheory.Functor.map_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [reassoc_of% c1, reassoc_of% c2, reassoc_of% c3]
  rfl

end Carre

section Echange

variable {A B C D : Type*} [Category* A] [Category* B] [Category* C] [Category* D]
  [Abelian A] [Abelian B] [Abelian C] [Abelian D]
  [HasDerivedCategory A] [HasDerivedCategory B] [HasDerivedCategory C] [HasDerivedCategory D]
  [EnoughInjectives A] [EnoughInjectives B] [EnoughInjectives C] [EnoughInjectives D]
  {R₁ : B ⥤ A} {G : A ⥤ C} {H : B ⥤ D} {R₂ : D ⥤ C}
  [R₁.Additive] [G.Additive] [H.Additive] [R₂.Additive]
  [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  [PreservesFiniteLimits H] [PreservesFiniteColimits H] [H.PreservesInjectiveObjects]
  [R₁.PreservesInjectiveObjects]

end Echange

section Mate

variable {A B C D : Type*}
  [Category* A]
  [Category* B]
  [Category* C]
  [Category* D]
  [Abelian A]
  [Abelian B]
  [Abelian C]
  [Abelian D]
  [HasDerivedCategory A]
  [HasDerivedCategory B]
  [HasDerivedCategory C]
  [HasDerivedCategory D]
  [EnoughInjectives A]
  [EnoughInjectives B]
  [EnoughInjectives C]
  [EnoughInjectives D]
  {L₁ : A ⥤ B}
  {R₁ : B ⥤ A}
  {L₂ : C ⥤ D}
  {R₂ : D ⥤ C}
  {G : A ⥤ C}
  {H : B ⥤ D}
  [L₁.Additive]
  [R₁.Additive]
  [L₂.Additive]
  [R₂.Additive]
  [G.Additive]
  [H.Additive]
  [PreservesFiniteLimits L₁]
  [PreservesFiniteColimits L₁]
  [PreservesFiniteLimits L₂]
  [PreservesFiniteColimits L₂]
  [PreservesFiniteLimits G]
  [PreservesFiniteColimits G]
  [PreservesFiniteLimits H]
  [PreservesFiniteColimits H]
  [H.PreservesInjectiveObjects]
  [R₁.PreservesInjectiveObjects]

end Mate

end WeilConjectures.Homological

namespace WeilConjectures.Etale

open AlgebraicGeometry FiniteFields.Etale WeilConjectures.Etale WeilConjectures.Homological

variable {U P U' P' : Scheme.{0}}
  {j : U ⟶ P}
  [IsOpenImmersion j]
  {j' : U' ⟶ P'}
  [IsOpenImmersion j']

end WeilConjectures.Etale
end

end
