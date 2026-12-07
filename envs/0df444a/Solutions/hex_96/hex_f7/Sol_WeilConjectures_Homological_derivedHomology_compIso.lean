-- Prove2me | solution 1 for WeilConjectures.Homological.derivedHomology_compIso
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T03:29:54.301007+00:00
-- url     : https://prove2.me/submissions/bcb29625-d19e-4252-898a-d68175e726fe

import Mathlib
import Theorems.hex_b0.hex_46.Thm_WeilConjectures_CurveTrace_Trace_derivedCompIso_Q
import Theorems.hex_0b.hex_0c.Thm_WeilConjectures_Homological_cochainHomologyNatIso_comp_prime
import Theorems.hex_80.hex_ba.Thm_WeilConjectures_Homological_derivedHomologyNatIso_hom_Q
import Definitions.hex_3c.hex_0e.Def_AlgebraicCurve_Correspondence
import Definitions.hex_23.hex_e2.Def_AlgebraicCurve_FunctionFieldWeilPairingDivisorial
import Definitions.hex_23.hex_31.Def_AlgebraicGeometry_ModulesProjPresentation
import Definitions.hex_9e.hex_0b.Def_ModularCurve_CanonicalDivisor
import Definitions.hex_59.hex_68.Def_WeilConjectures_zetaFunction

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Homological.derivedHomology_compIso`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory CategoryTheory.Limits

open private WeilConjectures.PoincareDuality.TraceFK.cochainHomologyNatIso WeilConjectures.PoincareDuality.TraceFK.derivedHomologyNatIso from Definitions.hex_b8.hex_6f.Def_WeilConjectures_PoincareDuality_TraceFKExactHomologyNat

open WeilConjectures.CurveTrace.FrameClass.DerivedLocal (derivedCompIso)
open WeilConjectures.CurveTrace.Trace (derivedCompIso_Q)


namespace WeilConjectures.Homological

section ShortComplexComp

variable {C D E : Type*} [Category* C] [Category* D] [Category* E] [Abelian C] [Abelian D] [Abelian E]
  (F : C ⥤ D) (G : D ⥤ E) [F.Additive] [G.Additive]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [PreservesFiniteLimits G] [PreservesFiniteColimits G]

end ShortComplexComp

section Cochain

variable {C D E : Type*} [Category* C] [Category* D] [Category* E] [Abelian C] [Abelian D] [Abelian E]

local notation "cHN" => WeilConjectures.PoincareDuality.TraceFK.cochainHomologyNatIso

end Cochain

section Derived

variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
  [HasDerivedCategory A] [HasDerivedCategory B]

local notation "dHN" => WeilConjectures.PoincareDuality.TraceFK.derivedHomologyNatIso
local notation "cHN" => WeilConjectures.PoincareDuality.TraceFK.cochainHomologyNatIso

end Derived

section DerivedFun

variable {A B C : Type*} [Category* A] [Category* B] [Category* C] [Abelian A] [Abelian B] [Abelian C]
  [HasDerivedCategory A] [HasDerivedCategory B] [HasDerivedCategory C]

local notation "dHN" => WeilConjectures.PoincareDuality.TraceFK.derivedHomologyNatIso
local notation "cHN" => WeilConjectures.PoincareDuality.TraceFK.cochainHomologyNatIso

omit [Abelian C] in
private lemma chainComp {P Q R S S' T U V Y : C} (a : P ⟶ Q) (b : Q ⟶ R) (q : R ⟶ S) (x : S ⟶ S')
    (y : S' ⟶ S) (h : S ⟶ T) (k : T ⟶ U) (g : U ⟶ V) (h2 : R ⟶ T) (k2 : T ⟶ Y) (k1 : Y ⟶ U)
    (hxy : x ≫ y = 𝟙 S) (hn : q ≫ h = h2) (hk : k = k2 ≫ k1) :
    a ≫ b ≫ q ≫ x ≫ y ≫ h ≫ k ≫ g = a ≫ b ≫ h2 ≫ k2 ≫ k1 ≫ g := by
  rw [reassoc_of% hxy, reassoc_of% hn, hk, Category.assoc]

/-- Cohomology of the composition isomorphism of derived exact functors -/
theorem _root_.solution (F : A ⥤ B) (G : B ⥤ C) [F.Additive] [PreservesFiniteLimits F]
    [PreservesFiniteColimits F] [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    (i : ℤ) (M : DerivedCategory A) :
    (DerivedCategory.homologyFunctor C i).map ((derivedCompIso F G).hom.app M) ≫
        (dHN (F ⋙ G) i).hom.app M =
      (dHN G i).hom.app (F.mapDerivedCategory.obj M) ≫ G.map ((dHN F i).hom.app M) := by
  let H := DerivedCategory.homologyFunctor C i
  let τ₁ : (F.mapDerivedCategory ⋙ G.mapDerivedCategory) ⋙ H ⟶
      DerivedCategory.homologyFunctor A i ⋙ F ⋙ G :=
    Functor.whiskerRight (derivedCompIso F G).hom H ≫ (dHN (F ⋙ G) i).hom
  let τ₂ : (F.mapDerivedCategory ⋙ G.mapDerivedCategory) ⋙ H ⟶
      DerivedCategory.homologyFunctor A i ⋙ F ⋙ G :=
    (Functor.associator _ _ _).hom ≫ Functor.whiskerLeft F.mapDerivedCategory (dHN G i).hom ≫
      (Functor.associator _ _ _).inv ≫ Functor.whiskerRight (dHN F i).hom G ≫
      (Functor.associator _ _ _).hom
  have key : τ₁ = τ₂ := by
    refine Localization.natTrans_ext DerivedCategory.Q (HomologicalComplex.quasiIso A (.up ℤ))
      (fun P ↦ ?_)
    have nG := (dHN G i).hom.naturality (F.mapDerivedCategoryFactors.inv.app P)
    simp only [Functor.comp_map] at nG
    have rG : (dHN G i).hom.app (F.mapDerivedCategory.obj (DerivedCategory.Q.obj P)) =
        H.map (G.mapDerivedCategory.map (F.mapDerivedCategoryFactors.hom.app P)) ≫
          (dHN G i).hom.app (DerivedCategory.Q.obj ((F.mapHomologicalComplex _).obj P)) ≫
          G.map ((DerivedCategory.homologyFunctor B i).map (F.mapDerivedCategoryFactors.inv.app P)) := by
      erw [← nG]
      rw [← Functor.map_comp_assoc, ← Functor.map_comp, Iso.hom_inv_id_app]
      simp
    simp only [τ₁, τ₂, NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
      Functor.associator_hom_app, Functor.associator_inv_app, Category.id_comp, Category.comp_id]
    rw [derivedCompIso_Q, derivedHomologyNatIso_hom_Q, rG, derivedHomologyNatIso_hom_Q,
      derivedHomologyNatIso_hom_Q]
    have hn := (DerivedCategory.homologyFunctorFactors C i).hom.naturality
      ((Functor.mapHomologicalComplexCompIso (Iso.refl (F ⋙ G)) (.up ℤ)).hom.app P)
    have hc : (HomologicalComplex.homologyFunctor C _ i).map
        ((Functor.mapHomologicalComplexCompIso (Iso.refl (F ⋙ G)) (ComplexShape.up ℤ)).hom.app P) =
          𝟙 _ := by
      have : (Functor.mapHomologicalComplexCompIso (Iso.refl (F ⋙ G)) (ComplexShape.up ℤ)).hom.app P =
          𝟙 _ := by ext n; simp; rfl
      rw [this, CategoryTheory.Functor.map_id]
    rw [hc] at hn
    simp only [Functor.comp_map, Category.comp_id] at hn
    have hG : G.map ((DerivedCategory.homologyFunctorFactors B i).inv.app ((F.mapHomologicalComplex _).obj P)) ≫
        G.map ((DerivedCategory.homologyFunctor B i).map (F.mapDerivedCategoryFactors.inv.app P)) ≫
        G.map ((DerivedCategory.homologyFunctor B i).map (F.mapDerivedCategoryFactors.hom.app P) ≫
          (DerivedCategory.homologyFunctorFactors B i).hom.app ((F.mapHomologicalComplex _).obj P) ≫
          (cHN F i).hom.app P ≫ F.map ((DerivedCategory.homologyFunctorFactors A i).inv.app P)) =
        G.map ((cHN F i).hom.app P) ≫ G.map (F.map ((DerivedCategory.homologyFunctorFactors A i).inv.app P)) := by
      simp only [← Functor.map_comp]
      congr 1
      simp only [← Functor.map_comp_assoc, Iso.inv_hom_id_app]
      erw [CategoryTheory.Functor.map_id, Category.id_comp]
      exact Iso.inv_hom_id_app_assoc _ _ _
    simp only [Functor.map_comp, Category.assoc] at hG ⊢
    rw [hG]
    exact chainComp _ _ _ _ _ _ _ _ _ _ _
      (by rw [← Functor.map_comp, Iso.inv_hom_id_app]; exact CategoryTheory.Functor.map_id _ _) hn
      (WeilConjectures.Homological.cochainHomologyNatIso_comp_prime F G i P)
  have := congr_app key M
  simpa [τ₁, τ₂] using this

end DerivedFun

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


end Carre

section CarreSingle

variable {A B C D : Type*} [Category* A] [Category* B] [Category* C] [Category* D]
  [Abelian A] [Abelian B] [Abelian C] [Abelian D]
  [HasDerivedCategory A] [HasDerivedCategory B] [HasDerivedCategory C] [HasDerivedCategory D]
  {F₁ : A ⥤ B} {F₂ : B ⥤ D} {F₃ : A ⥤ C} {F₄ : C ⥤ D}
  [F₁.Additive] [F₂.Additive] [F₃.Additive] [F₄.Additive]
  [PreservesFiniteLimits F₁] [PreservesFiniteColimits F₁]
  [PreservesFiniteLimits F₂] [PreservesFiniteColimits F₂]
  [PreservesFiniteLimits F₃] [PreservesFiniteColimits F₃]
  [PreservesFiniteLimits F₄] [PreservesFiniteColimits F₄]


end CarreSingle

end WeilConjectures.Homological
end

end
