-- Prove2me | solution 1 for WeilConjectures.CurveTrace.ParallelComponents.Comparison.semilinearResolutionMap_sections
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T03:18:46.379575+00:00
-- url     : https://prove2.me/submissions/17e93d60-0963-4fd2-bf24-6d5d8d06a4d4

import Mathlib
import Definitions.hex_0b.hex_34.Def_WeilConjectures_CurveTrace_TwistRootFinitePushPullback
import Theorems.hex_90.hex_a2.Thm_WeilConjectures_CurveTrace_Godement_strictPullbackCoefficient_f
import Theorems.hex_c3.hex_6c.Thm_WeilConjectures_CurveTrace_globalSections_baseChange_square
import Definitions.hex_86.hex_73.Def_WeilConjectures_CurveTrace_PerfectComponentsComparisonFiniteHeavy1

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.CurveTrace.ParallelComponents.Comparison.semilinearResolutionMap_sections`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section
open CategoryTheory HomologicalComplex

namespace WeilConjectures.CurveTrace

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {C D E : Type*} [Category* C] [Category* D] [Category* E]
  [Preadditive C] [Preadditive D] [Preadditive E]
  (F : C ⥤ D) (G : D ⥤ E) [F.Additive] [G.Additive]

theorem mapComplexComp_refl_hom {I : Type*} {c : ComplexShape I} (K : HomologicalComplex C c) :
    ((Functor.mapHomologicalComplexCompIso (Iso.refl (F ⋙ G)) c).app K).hom =
      𝟙 (((F ⋙ G).mapHomologicalComplex c).obj K) := by
  ext i
  simp [Functor.mapHomologicalComplexCompIso]
  rfl

end WeilConjectures.CurveTrace
end

end

section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
namespace WeilConjectures.CurveTrace.ParallelComponents.Comparison

variable {X Y : Scheme.{0}} (f : Y ⟶ X) [IsFinite f]
  (a : Aut X) (b : Aut Y) (h : b.hom ≫ f = f ≫ a.hom)

variable (F H : SmallEtaleAbelianSheaf Y) (v : (smallEtalePullback b.hom).obj F ⟶ H)

include h in

theorem finiteSemilinearSections_square :
    (pushforwardGlobalSectionsIso f F).hom ≫
      (Godement.sectionsPullback a.hom).app ((smallEtalePushforward f).obj F) ≫
        CompactSupportModel.sectionsFunctor.map (finiteSemilinearCoefficientMap f a b h F H v) =
    (Godement.sectionsPullback b.hom).app F ≫ CompactSupportModel.sectionsFunctor.map v ≫
      (pushforwardGlobalSectionsIso f H).hom := by
  have hs := congrArg (fun u => u ≫ CompactSupportModel.sectionsFunctor.map
    ((smallEtalePushforward f).map v))
    (globalSections_baseChange_square (finiteSemilinearSquare f a b h) F)
  have hn := congrArg (fun u => (Godement.sectionsPullback b.hom).app F ≫ u)
    (pushforwardGlobalSectionsIso_naturality f v).symm
  simpa only [finiteSemilinearCoefficientMap, Functor.map_comp, Category.assoc] using hs.trans hn

end WeilConjectures.CurveTrace.ParallelComponents.Comparison
end

end

section

attribute [local instance] WeilConjectures.CurveTrace.ParallelComponents.Comparison.finitePushAutIsoA WeilConjectures.CurveTrace.ParallelComponents.Comparison.finitePushAutIsoB

set_option Elab.async false

noncomputable section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits Abelian AlgebraicGeometry FiniteFields.Etale HomologicalComplex
open WeilConjectures.Etale
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 400000

namespace WeilConjectures.CurveTrace.ParallelComponents.Comparison
attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale WeilConjectures.Etale.hasDerivedCategoryAb WeilConjectures.CurveTrace.ParallelComponents.Comparison.pushedResolutionUnit

variable {X Y : Scheme.{0}} (f : Y ⟶ X) [IsFinite f]
  (a : Aut X) (b : Aut Y) (h : b.hom ≫ f = f ≫ a.hom)
  (F H : SmallEtaleAbelianSheaf Y) (v : (smallEtalePullback b.hom).obj F ⟶ H)

include h in

/-- Global sections of the semilinear resolution map -/
theorem _root_.solution :
    ((NatTrans.mapHomologicalComplex (Godement.sectionsPullback a.hom) (ComplexShape.up ℤ)).app
        (pushedResolution f F).obj ≫
      ((Functor.mapHomologicalComplexCompIso (Iso.refl (Godement.pulledSectionsFunctor a.hom))
        (ComplexShape.up ℤ)).app (pushedResolution f F).obj).inv ≫
      ((CompactSupportModel.sectionsFunctor (X := X)).mapHomologicalComplex (ComplexShape.up ℤ)).map
        (semilinearResolutionMap f a b h F H v)) ≫
      (pushedSectionsIso f (Godement.Normalized.plus Y H)).hom.hom =
    (pushedSectionsIso f (Godement.Normalized.plus Y F)).hom.hom ≫
      (Godement.strictPullbackCoefficient b.hom F v).hom := by
  ext q : 1
  have hsq := finiteSemilinearSections_square f a b h ((Godement.Normalized.extended Y F).X q)
    ((Godement.Normalized.extended Y H).X q)
    ((Godement.pulledBaseChange b.hom F ≫
      extendMap ((Godement.Normalized.complexFunctor Y).map v) ComplexShape.embeddingUpNat).f q)
  have e1 : ((Functor.mapHomologicalComplexCompIso
      (Iso.refl (smallEtalePushforward f ⋙ smallEtalePullback a.hom)) (ComplexShape.up ℤ)).app
        (Godement.Normalized.extended Y F)).inv.f q = 𝟙 _ := by
    rw [mapComplexComp_refl_inv]; rfl
  have e2 : ((Functor.mapHomologicalComplexCompIso
      (Iso.refl (smallEtalePullback b.hom ⋙ smallEtalePushforward f)) (ComplexShape.up ℤ)).app
        (Godement.Normalized.extended Y F)).hom.f q = 𝟙 _ := by
    rw [mapComplexComp_refl_hom]; rfl
  have pF : (pushedSectionsIso f (Godement.Normalized.plus Y F)).hom.hom.f q =
      (pushforwardGlobalSectionsIso f ((Godement.Normalized.extended Y F).X q)).inv := rfl
  have pH : (pushedSectionsIso f (Godement.Normalized.plus Y H)).hom.hom.f q =
      (pushforwardGlobalSectionsIso f ((Godement.Normalized.extended Y H).X q)).inv := rfl
  simp only [finiteSemilinearCoefficientMap, HomologicalComplex.comp_f, CategoryTheory.Functor.map_comp,
    Category.assoc] at hsq
  simp only [HomologicalComplex.comp_f]
  rw [Godement.strictPullbackCoefficient_f, pF, pH]
  erw [mapComplexComp_refl_inv, Category.id_comp]
  simp only [HomologicalComplex.comp_f, NatTrans.mapHomologicalComplex_app_f,
    Functor.mapHomologicalComplex_map_f, semilinearResolutionMap, Category.assoc, e1, e2,
    Category.id_comp, CategoryTheory.Functor.map_comp]
  apply (cancel_epi (pushforwardGlobalSectionsIso f ((Godement.Normalized.extended Y F).X q)).hom).1
  rw [Iso.hom_inv_id_assoc]
  erw [CategoryTheory.Functor.map_id, Category.id_comp, CategoryTheory.Functor.map_id, Category.id_comp]
  erw [reassoc_of% hsq]
  rw [Iso.hom_inv_id, Category.comp_id]

end WeilConjectures.CurveTrace.ParallelComponents.Comparison
end

end
