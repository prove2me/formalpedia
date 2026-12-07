-- Prove2me | solution 1 for WeilConjectures.CurveTrace.Trace.sections_bcLambda
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T05:50:18.028996+00:00
-- url     : https://prove2.me/submissions/81700460-5fec-4acc-bd20-9627f8a5b8c6

import Mathlib
import Definitions.hex_79.hex_9f.Def_WeilConjectures_CurveTrace_TraceClosed
import Theorems.hex_c3.hex_6c.Thm_WeilConjectures_CurveTrace_globalSections_baseChange_square

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.CurveTrace.Trace.sections_bcLambda`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
namespace WeilConjectures.CurveTrace.CompactFrobenius
open CoefficientComplex CoefficientComplex.Coefficients FrameClass.DerivedLocal
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable (n : ℕ) {X Y : Scheme.{0}} (f : X ⟶ Y) [IsIso f]

theorem nativeSectionsPullbackIso_forget :
    ((Functor.whiskeringRight (Sheaves Y n) (ModuleCat.{1} (ZMod n)) Ab.{1}).obj
      (forget₂ (ModuleCat.{1} (ZMod n)) Ab.{1})).map
        (nativeSectionsPullbackIso n f).hom = (sectionsPullbackForgetIso n f).hom :=
  ((Functor.FullyFaithful.ofFullyFaithful
    (forget₂ (ModuleCat.{1} (ZMod n)) Ab.{1})).whiskeringRight (Sheaves Y n)).map_preimage
      (sectionsPullbackForgetIso n f).hom

end WeilConjectures.CurveTrace.CompactFrobenius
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

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

namespace WeilConjectures.CurveTrace.Trace

open CoefficientComplex CoefficientComplex.Coefficients CompactFrobenius FrameClass.DerivedLocal

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable (n : ℕ) {κ : Type} [Field κ] [Finite κ] (p : ℕ) [Fact p.Prime] [CharP κ p]
  {X U : Scheme.{0}} (c : X ⟶ Spec (.of κ)) (j : U ⟶ X) [IsOpenImmersion j]

section OnComplexGeneric

variable {C D E : Type*} [Category* C] [Category* D] [Category* E] [Abelian C] [Abelian D]
  [HasDerivedCategory C] [HasDerivedCategory D] (F : C ⥤ D) [F.Additive]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F]

end OnComplexGeneric

lemma map_inv_hom_app_assoc' {C₀ D₀ E₀ : Type*} [Category* C₀] [Category* D₀] [Category* E₀]
    {F₁ F₂ : C₀ ⥤ D₀} (G : D₀ ⥤ E₀) (α : F₁ ≅ F₂) (X : C₀) {Z : E₀}
    (h : G.obj (F₂.obj X) ⟶ Z) : G.map (α.inv.app X) ≫ G.map (α.hom.app X) ≫ h = h := by
  rw [← Functor.map_comp_assoc, Iso.inv_hom_id_app, CategoryTheory.Functor.map_id, Category.id_comp]

end WeilConjectures.CurveTrace.Trace
end

end

section

set_option Elab.async false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale CategoryTheory.Abelian

namespace WeilConjectures.CurveTrace.Trace

open CoefficientComplex CoefficientComplex.Coefficients CompactFrobenius FrameClass.DerivedLocal

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

section Push

variable (n : ℕ) {Y Y' : Scheme.{0}} (g : Y' ⟶ Y)

attribute [local instance] WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.hasDerivedCategorySheaves
attribute [local instance] WeilConjectures.Etale.hasDerivedCategoryModuleCat

theorem pushSectionsIso_forget_app (M : Sheaves Y' n) :
    (forget₂ (ModuleCat.{1} (ZMod n)) Ab.{1}).map ((pushSectionsIso n g).hom.app M) =
      (pushSectionsForgetIso n g).hom.app M :=
  NatTrans.congr_app (((Functor.FullyFaithful.ofFullyFaithful
    (forget₂ (ModuleCat.{1} (ZMod n)) Ab.{1})).whiskeringRight _).map_preimage
      (pushSectionsForgetIso n g).hom) M

variable [IsFinite g]

end Push

section BaseChange

variable (n : ℕ) {Y Y' : Scheme.{0}} (g : Y' ⟶ Y) [IsFinite g] (σ : Y ⟶ Y) [IsIso σ]
  (σ' : Y' ⟶ Y') [IsIso σ'] (hσ : σ' ≫ g = g ≫ σ)

theorem bcΛ_forget (M : Sheaves Y' n) :
    (forgetFunctor Y n).map ((bcΛ n g σ σ' hσ).app M) = (bcForget n g σ σ' hσ).app M :=
  NatTrans.congr_app (((Functor.FullyFaithful.ofFullyFaithful (forgetFunctor Y n)).whiskeringRight
    _).map_preimage (bcForget n g σ σ' hσ)) M

theorem forget₂_sections_map {W : Scheme.{0}} {F G : Sheaves W n} (w : F ⟶ G) :
    (forget₂ (ModuleCat.{1} (ZMod n)) Ab.{1}).map ((nativeSections W n).map w) =
      (nativeSectionsForgetToHomIso W n).hom.app F ≫
        (CompactSupportModel.sectionsFunctor (X := W)).map ((forgetFunctor W n).map w) ≫
        (nativeSectionsForgetToHomIso W n).inv.app G := by
  have h := (nativeSectionsForgetToHomIso W n).hom.naturality w
  simp only [Functor.comp_map] at h
  rw [← reassoc_of% h, Iso.hom_inv_id_app]
  exact (Category.comp_id _).symm

theorem forget₂_nativeSectionsPullbackIso_app {W : Scheme.{0}} (τ : W ⟶ W) [IsIso τ] (F : Sheaves W n) :
    (forget₂ (ModuleCat.{1} (ZMod n)) Ab.{1}).map ((nativeSectionsPullbackIso n τ).hom.app F) =
      (sectionsPullbackForgetIso n τ).hom.app F :=
  NatTrans.congr_app (nativeSectionsPullbackIso_forget n τ) F

include hσ in

theorem sections_bc_square (F F' H : SmallEtaleAbelianSheaf Y') (w₁ : (smallEtalePullback σ').obj F ⟶ F')
    (w₂ : F' ⟶ H) :
    (Godement.sectionsPullback σ).app ((smallEtalePushforward g).obj F) ≫
      (CompactSupportModel.sectionsFunctor (X := Y)).map ((bcMap (bcSquare g σ σ' hσ)).app F) ≫
      (CompactSupportModel.sectionsFunctor (X := Y)).map ((smallEtalePushforward g).map w₁) ≫
      (CompactSupportModel.sectionsFunctor (X := Y)).map ((smallEtalePushforward g).map w₂) ≫
      (pushforwardGlobalSectionsIso g H).inv =
    (pushforwardGlobalSectionsIso g F).inv ≫ (Godement.sectionsPullback σ').app F ≫
      (CompactSupportModel.sectionsFunctor (X := Y')).map w₁ ≫
      (CompactSupportModel.sectionsFunctor (X := Y')).map w₂ := by
  have h := ParallelComponents.Comparison.finiteSemilinearSections_square g (asIso σ) (asIso σ') hσ
    F H (w₁ ≫ w₂)
  simp only [ParallelComponents.Comparison.finiteSemilinearCoefficientMap, Functor.map_comp,
    Category.assoc] at h
  rw [Iso.eq_inv_comp, ← Category.assoc, ← Category.assoc, ← Category.assoc, ← Category.assoc,
    Iso.comp_inv_eq]
  simp only [Category.assoc]
  exact h

set_option maxHeartbeats 400000 in

/-- Global sections of the base change map for a finite pushforward -/
theorem _root_.solution (M H : Sheaves Y' n) (v : (coefficientPullback n σ').obj M ⟶ H) :
    (nativeSectionsPullbackIso n σ).hom.app ((CoefficientFibre.coefficientPushforward n g).obj M) ≫
      (nativeSections Y n).map ((bcΛ n g σ σ' hσ).app M ≫ (CoefficientFibre.coefficientPushforward n g).map v) ≫
      (pushSectionsIso n g).hom.app H =
    (pushSectionsIso n g).hom.app M ≫ (nativeSectionsPullbackIso n σ').hom.app M ≫
      (nativeSections Y' n).map v := by
  apply (forget₂ (ModuleCat.{1} (ZMod n)) Ab.{1}).map_injective
  have hPF := (CoefficientFibre.coefficientPushforwardForgetIso n g).hom.naturality v
  simp only [Functor.comp_map] at hPF
  have hsP := (Godement.sectionsPullback σ).naturality
    ((CoefficientFibre.coefficientPushforwardForgetIso n g).hom.app M)
  simp only [Functor.comp_map] at hsP
  simp only [Functor.map_comp, forget₂_nativeSectionsPullbackIso_app, pushSectionsIso_forget_app,
    forget₂_sections_map, bcΛ_forget, sectionsPullbackForgetIso, pushSectionsForgetIso, bcForget,
    Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app, Functor.associator_hom_app,
    Functor.associator_inv_app, Functor.isoWhiskerLeft_hom, Functor.isoWhiskerRight_hom,
    Functor.whiskerLeft_app, Functor.whiskerRight_app, NatIso.ofComponents_hom_app, asIso_hom,
    Category.id_comp, Category.comp_id, Category.assoc, Iso.inv_hom_id_app_assoc,
    map_inv_hom_app_assoc']
  simp only [← Functor.map_comp_assoc]
  try simp only [Category.assoc]
  rw [hPF, Iso.inv_hom_id_app_assoc]
  simp only [Functor.map_comp, Category.assoc]
  rw [← reassoc_of% hsP, reassoc_of% (sections_bc_square g σ σ' hσ _ _ _
    ((coefficientPullbackForgetIso n σ').inv.app M) ((forgetFunctor Y' n).map v))]

end BaseChange

section ClosedR1Ab

variable {Xb Ub Zb Zh : Scheme.{0}}
  (ι : Ub ⟶ Xb)
  [IsOpenImmersion ι]
  (ib : Zb ⟶ Xb)
  [IsClosedImmersion ib]
  (ip : Zh ⟶ Ub)
  [IsClosedImmersion ip]
  (ιZ : Zh ⟶ Zb)
  [IsOpenImmersion ιZ]

variable (σ : Xb ⟶ Xb)
  (σZ : Zb ⟶ Zb)
  (F : Ub ⟶ Ub)

variable {Z U : Scheme.{0}} (iZ : Z ⟶ U) (π : Ub ⟶ U) (πZ : Zh ⟶ Z) (H : IsPullback πZ ip iZ π)

end ClosedR1Ab

section ClosedR1Lambda

variable (n : ℕ)

variable {Xb Ub Zb Zh Z U : Scheme.{0}}
  (ι : Ub ⟶ Xb)
  [IsOpenImmersion ι]
  (ib : Zb ⟶ Xb)
  [IsClosedImmersion ib]
  (ip : Zh ⟶ Ub)
  [IsClosedImmersion ip]
  (ιZ : Zh ⟶ Zb)
  [IsOpenImmersion ιZ]
  (iZ : Z ⟶ U)
  (π : Ub ⟶ U)
  (πZ : Zh ⟶ Z)
  (H : IsPullback πZ ip iZ π)

variable (σ : Xb ⟶ Xb)
  [IsIso σ]
  (σZ : Zb ⟶ Zb)
  [IsIso σZ]
  (hσ : σZ ≫ ib = ib ≫ σ)
  (F : Ub ⟶ Ub)

end ClosedR1Lambda

section Closed

variable (n : ℕ) {κ : Type} [Field κ] [Finite κ] (p : ℕ) [Fact p.Prime] [CharP κ p]
  {X U Z : Scheme.{0}} (c : X ⟶ Spec (.of κ)) (jX : U ⟶ X) [IsOpenImmersion jX]
  (iZ : Z ⟶ U) [IsClosedImmersion iZ]

variable [IsProper c] [IsProper (iZ ≫ jX ≫ c)]

variable (P : CochainComplex (Sheaves Z n) ℤ) (m : ℤ) [P.IsStrictlyGE m]
  [CochainComplex.IsStrictlyGE (((CoefficientFibre.coefficientPushforward n iZ).mapHomologicalComplex
    (ComplexShape.up ℤ)).obj P) m]

end Closed

end WeilConjectures.CurveTrace.Trace
end

end
