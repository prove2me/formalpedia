-- Prove2me | solution 1 for WeilConjectures.Etale.pullPlusShriekComp_id_left_gen
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T11:01:51.425368+00:00
-- url     : https://prove2.me/submissions/6e6991d1-33e9-40b9-a115-ab839baaeef0

import Mathlib
import Definitions.hex_3a.hex_7d.Def_WeilConjectures_Etale_PullPlusShriekCompIdLeftDefs
import Theorems.hex_15.hex_e4.Thm_WeilConjectures_Etale_derivedCompIso_Q
import Theorems.hex_73.hex_3a.Thm_WeilConjectures_Etale_shriekIdPlus_hom_app_quotient

attribute [local instance] WeilConjectures.Etale.sq1dShriekLimits WeilConjectures.Etale.o3bc5gaShriekLimits

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.pullPlusShriekComp_id_left_gen`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits
namespace WeilConjectures.CurveTrace.FrameClass.DerivedLocal
variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  [HasDerivedCategory C] [HasDerivedCategory D]
  {F G : C ⥤ D} [F.Additive] [G.Additive]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [PreservesFiniteLimits G] [PreservesFiniteColimits G]

theorem derivedNatIso_Q (e : F ≅ G) (P : CochainComplex C ℤ) :
    (derivedNatIso e).hom.app (DerivedCategory.Q.obj P) =
      F.mapDerivedCategoryFactors.hom.app P ≫
        DerivedCategory.Q.map ((NatIso.mapHomologicalComplex e (.up ℤ)).hom.app P) ≫
          G.mapDerivedCategoryFactors.inv.app P := by
  let H := Localization.fullyFaithfulWhiskeringLeft
    (DerivedCategory.Q : CochainComplex C ℤ ⥤ DerivedCategory C)
    (HomologicalComplex.quasiIso C (.up ℤ)) (DerivedCategory D)
  exact congrArg (fun t => t.app P) (H.map_preimage
    (F.mapDerivedCategoryFactors ≪≫
      Functor.isoWhiskerRight (NatIso.mapHomologicalComplex e (.up ℤ)) DerivedCategory.Q ≪≫
        G.mapDerivedCategoryFactors.symm).hom)

section Composite
variable {E : Type*} [Category* E] [Abelian E] [HasDerivedCategory E]
  (F : C ⥤ D) (H : D ⥤ E) [F.Additive] [H.Additive]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [PreservesFiniteLimits H] [PreservesFiniteColimits H]

end Composite

end WeilConjectures.CurveTrace.FrameClass.DerivedLocal
end

end

section

set_option autoImplicit false

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Additivity (pullPlus pullFactors ι_map_pullQIso plusQIso_naturality)
open WeilConjectures.TraceFormula.Proj (plusQIso)
open WeilConjectures.CurveTrace.FrameClass.DerivedLocal (derivedNatIso derivedNatIso_Q derivedCompIso)

namespace WeilConjectures.Etale

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

section Lecture

variable {C D E : Type*} [Category* C] [Category* D] [Category* E] [Abelian C] [Abelian D]
  [Abelian E] [HasDerivedCategory C] [HasDerivedCategory D] [HasDerivedCategory E]
  (F : C ⥤ D) (H : D ⥤ E) [F.Additive] [H.Additive]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [PreservesFiniteLimits H] [PreservesFiniteColimits H]

end Lecture

private lemma ι_map_pullFactors_hom {C C' : Type*} [Category* C] [Category* C'] [Abelian C]
    [Abelian C'] [HasDerivedCategory C] [HasDerivedCategory C'] (P : C ⥤ C') [P.Additive]
    [PreservesFiniteLimits P] [PreservesFiniteColimits P] (L : CochainComplex.Plus C) :
    DerivedCategory.Plus.ι.map ((pullFactors P).hom.app ((HomotopyCategory.Plus.quotient C).obj L)) =
      P.mapDerivedCategory.map (plusQIso L).hom ≫ P.mapDerivedCategoryFactors.hom.app L.obj ≫
        (plusQIso (P.mapCochainComplexPlus.obj L)).inv :=
  ι_map_pullQIso P L

private lemma ι_map_Qh_quotient_map {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory C]
    {L L' : CochainComplex.Plus C} (φ : L ⟶ L') :
    DerivedCategory.Plus.ι.map
        (DerivedCategory.Plus.Qh.map ((HomotopyCategory.Plus.quotient C).map φ)) =
      (plusQIso L).hom ≫ DerivedCategory.Q.map φ.hom ≫ (plusQIso L').inv := by
  rw [← cancel_mono (plusQIso L').hom, Category.assoc, Category.assoc, Iso.inv_hom_id,
    Category.comp_id]
  exact plusQIso_naturality φ

/-- Unit axiom for the composition of extensions by zero, general form -/
theorem _root_.solution {X T : Scheme.{0}} (u v : X ⟶ T) [IsOpenImmersion u]
    [IsOpenImmersion v] (hv : v = u) (c : shriek v ≅ shriek (𝟙 X) ⋙ shriek u)
    (hc : c.hom ≫ Functor.whiskerRight (shriekIdIso X).hom (shriek u) ≫
      (Functor.leftUnitor (shriek u)).hom = eqToHom (by subst hv; rfl)) :
    (((ObjectProperty.fullyFaithfulι _).whiskeringRight _).preimageIso
        (X := pullPlus (shriek v)) (Y := pullPlus (shriek (𝟙 X)) ⋙ pullPlus (shriek u))
        (Functor.isoWhiskerLeft DerivedCategory.Plus.ι
          (derivedNatIso c ≪≫ (derivedCompIso (shriek (𝟙 X)) (shriek u)).symm))).hom ≫
      Functor.whiskerRight (shriekIdPlus X).hom (pullPlus (shriek u)) ≫
        (Functor.leftUnitor _).hom = eqToHom (by subst hv; rfl) := by
  subst hv
  simp only [eqToHom_refl] at hc ⊢
  refine Localization.natTrans_ext DerivedCategory.Plus.Qh (HomotopyCategory.Plus.quasiIso _)
    (fun J ↦ ?_)
  obtain ⟨L, rfl⟩ := HomotopyCategory.Plus.quotient_obj_surjective J
  apply DerivedCategory.Plus.ι.map_injective
  have hι : DerivedCategory.Plus.ι.map ((((ObjectProperty.fullyFaithfulι _).whiskeringRight _).preimageIso
        (X := pullPlus (shriek v)) (Y := pullPlus (shriek (𝟙 X)) ⋙ pullPlus (shriek v))
        (Functor.isoWhiskerLeft DerivedCategory.Plus.ι
          (derivedNatIso c ≪≫ (derivedCompIso (shriek (𝟙 X)) (shriek v)).symm))).hom.app
          (DerivedCategory.Plus.Qh.obj ((HomotopyCategory.Plus.quotient _).obj L))) =
      (derivedNatIso c).hom.app (DerivedCategory.Plus.ι.obj
          (DerivedCategory.Plus.Qh.obj ((HomotopyCategory.Plus.quotient _).obj L))) ≫
        (derivedCompIso (shriek (𝟙 X)) (shriek v)).inv.app (DerivedCategory.Plus.ι.obj
          (DerivedCategory.Plus.Qh.obj ((HomotopyCategory.Plus.quotient _).obj L))) :=
    congr_app (((ObjectProperty.fullyFaithfulι _).whiskeringRight _).map_preimage
      (X := pullPlus (shriek v)) (Y := pullPlus (shriek (𝟙 X)) ⋙ pullPlus (shriek v))
      (Functor.isoWhiskerLeft DerivedCategory.Plus.ι
        (derivedNatIso c ≪≫ (derivedCompIso (shriek (𝟙 X)) (shriek v)).symm)).hom)
      (DerivedCategory.Plus.Qh.obj ((HomotopyCategory.Plus.quotient _).obj L))
  simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.leftUnitor_hom_app,
    Functor.map_comp, shriekIdPlus_hom_app_quotient, NatTrans.id_app]
  rw [hι]
  erw [CategoryTheory.Functor.map_id, Category.comp_id]
  change _ ≫ (shriek v).mapDerivedCategory.map (DerivedCategory.Plus.ι.map
      ((pullFactors (shriek (𝟙 X))).hom.app ((HomotopyCategory.Plus.quotient _).obj L))) ≫
    (shriek v).mapDerivedCategory.map (DerivedCategory.Plus.ι.map (DerivedCategory.Plus.Qh.map
      ((HomotopyCategory.Plus.quotient _).map (X := (shriek (𝟙 X)).mapCochainComplexPlus.obj L) (Y := L)
        (ObjectProperty.homMk
          ((NatTrans.mapHomologicalComplex (shriekIdIso X).hom (ComplexShape.up ℤ)).app L.obj))))) = _
  rw [ι_map_pullFactors_hom, ι_map_Qh_quotient_map]
  have n1 := (derivedNatIso c).hom.naturality (plusQIso L).inv
  have n2 := (derivedCompIso (shriek (𝟙 X)) (shriek v)).inv.naturality (plusQIso L).inv
  simp only [Functor.comp_map] at n1 n2
  rw [← cancel_epi ((shriek v).mapDerivedCategory.map ((plusQIso L).inv))]
  simp only [Category.assoc]
  erw [reassoc_of% n1, reassoc_of% n2]
  rw [derivedNatIso_Q]
  simp only [Functor.map_comp, Category.assoc]
  have e1 : (shriek v).mapDerivedCategory.map ((shriek (𝟙 X)).mapDerivedCategory.map (plusQIso L).inv) ≫
      (shriek v).mapDerivedCategory.map ((shriek (𝟙 X)).mapDerivedCategory.map (plusQIso L).hom) = 𝟙 _ := by
    rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp, Iso.inv_hom_id,
      CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
  have e2 : (shriek v).mapDerivedCategory.map (plusQIso ((shriek (𝟙 X)).mapCochainComplexPlus.obj L)).inv ≫
      (shriek v).mapDerivedCategory.map (plusQIso ((shriek (𝟙 X)).mapCochainComplexPlus.obj L)).hom =
        𝟙 _ := by
    rw [← CategoryTheory.Functor.map_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id]
  have hQ := derivedCompIso_Q (shriek (𝟙 X)) (shriek v) L.obj
  have e3 : (derivedCompIso (shriek (𝟙 X)) (shriek v)).inv.app (DerivedCategory.Q.obj L.obj) ≫
      (shriek v).mapDerivedCategory.map ((shriek (𝟙 X)).mapDerivedCategoryFactors.hom.app L.obj) =
      (shriek (𝟙 X) ⋙ shriek v).mapDerivedCategoryFactors.hom.app L.obj ≫
        DerivedCategory.Q.map ((Functor.mapHomologicalComplexCompIso (Iso.refl (shriek (𝟙 X) ⋙ shriek v))
          (.up ℤ)).inv.app L.obj) ≫
        (shriek v).mapDerivedCategoryFactors.inv.app (((shriek (𝟙 X)).mapHomologicalComplex _).obj L.obj) := by
    rw [← cancel_epi ((derivedCompIso (shriek (𝟙 X)) (shriek v)).hom.app (DerivedCategory.Q.obj L.obj)),
      Iso.hom_inv_id_app_assoc, hQ]
    simp only [Category.assoc]
    erw [Iso.inv_hom_id_app_assoc, ← DerivedCategory.Q.map_comp_assoc, Iso.hom_inv_id_app,
      CategoryTheory.Functor.map_id, Category.id_comp, Iso.hom_inv_id_app, Category.comp_id]
  have e4 := ((shriek v).mapDerivedCategoryFactors.inv.naturality
    ((NatTrans.mapHomologicalComplex (shriekIdIso X).hom (ComplexShape.up ℤ)).app L.obj))
  simp only [Functor.comp_map] at e4
  have e5 : ((NatIso.mapHomologicalComplex c (ComplexShape.up ℤ)).hom.app L.obj ≫
      (Functor.mapHomologicalComplexCompIso (Iso.refl (shriek (𝟙 X) ⋙ shriek v)) (.up ℤ)).inv.app L.obj) ≫
      ((shriek v).mapHomologicalComplex _).map
        ((NatTrans.mapHomologicalComplex (shriekIdIso X).hom (ComplexShape.up ℤ)).app L.obj) = 𝟙 _ := by
    rw [Category.assoc]
    apply HomologicalComplex.hom_ext
    intro n
    have := congr_app hc (L.obj.X n)
    simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.leftUnitor_hom_app,
      NatTrans.id_app] at this
    simp
    erw [Category.comp_id] at this
    erw [Category.id_comp]
    exact this
  erw [reassoc_of% e1, reassoc_of% e2, reassoc_of% e3, Iso.inv_hom_id_app_assoc, ← reassoc_of% e4,
    ← DerivedCategory.Q.map_comp_assoc, ← DerivedCategory.Q.map_comp_assoc]
  erw [e5]
  erw [CategoryTheory.Functor.map_id, Category.id_comp, Iso.hom_inv_id_app_assoc, Category.comp_id]

end WeilConjectures.Etale
end

end
