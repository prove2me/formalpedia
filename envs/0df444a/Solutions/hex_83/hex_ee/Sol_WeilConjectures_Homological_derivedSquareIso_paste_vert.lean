-- Prove2me | solution 1 for WeilConjectures.Homological.derivedSquareIso_paste_vert
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T03:34:56.817601+00:00
-- url     : https://prove2.me/submissions/cb156a4f-6cf4-46cf-b6d6-e55a50f9566e

import Mathlib
import Theorems.hex_b0.hex_46.Thm_WeilConjectures_CurveTrace_Trace_derivedCompIso_Q
import Theorems.hex_6e.hex_6c.Thm_WeilConjectures_CurveTrace_Trace_derivedCompIso_inv_Q
import Theorems.hex_5e.hex_ea.Thm_WeilConjectures_Homological_derivedSquareIso_hom_Q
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
# Solution of `WeilConjectures.Homological.derivedSquareIso_paste_vert`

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

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.Etale WeilConjectures.Homological


set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WeilConjectures.Homological

open WeilConjectures.CurveTrace.FrameClass.DerivedLocal (derivedNatIso derivedCompIso derivedNatIso_Q)
open WeilConjectures.CurveTrace.Trace (derivedCompIso_Q derivedCompIso_inv_Q)

section Collage

variable {A B C A' B' C' : Type*} [Category* A] [Category* B] [Category* C] [Category* A']
  [Category* B'] [Category* C'] [Abelian A] [Abelian B] [Abelian C] [Abelian A'] [Abelian B']
  [Abelian C'] [HasDerivedCategory A] [HasDerivedCategory B] [HasDerivedCategory C]
  [HasDerivedCategory A'] [HasDerivedCategory B'] [HasDerivedCategory C']
  {J : A ⥤ B} {K : B ⥤ C} {JK : A ⥤ C} {J' : A' ⥤ B'} {K' : B' ⥤ C'} {JK' : A' ⥤ C'}
  {u : A ⥤ A'} {p : B ⥤ B'} {x : C ⥤ C'}
  [J.Additive] [K.Additive] [JK.Additive] [J'.Additive] [K'.Additive] [JK'.Additive]
  [u.Additive] [p.Additive] [x.Additive]
  [PreservesFiniteLimits J] [PreservesFiniteColimits J] [PreservesFiniteLimits K]
  [PreservesFiniteColimits K] [PreservesFiniteLimits JK] [PreservesFiniteColimits JK]
  [PreservesFiniteLimits J'] [PreservesFiniteColimits J'] [PreservesFiniteLimits K']
  [PreservesFiniteColimits K'] [PreservesFiniteLimits JK'] [PreservesFiniteColimits JK']
  [PreservesFiniteLimits u] [PreservesFiniteColimits u] [PreservesFiniteLimits p]
  [PreservesFiniteColimits p] [PreservesFiniteLimits x] [PreservesFiniteColimits x]

private theorem derivedNatIso_inv_Q {F G : A ⥤ B} [F.Additive] [G.Additive]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [PreservesFiniteLimits G] [PreservesFiniteColimits G] (e : F ≅ G) (P : CochainComplex A ℤ) :
    (derivedNatIso e).inv.app (DerivedCategory.Q.obj P) =
      G.mapDerivedCategoryFactors.hom.app P ≫
        DerivedCategory.Q.map ((NatIso.mapHomologicalComplex e (.up ℤ)).inv.app P) ≫
          F.mapDerivedCategoryFactors.inv.app P := by
  rw [← cancel_epi ((derivedNatIso e).hom.app (DerivedCategory.Q.obj P)), Iso.hom_inv_id_app,
    derivedNatIso_Q]
  simp only [Category.assoc, Iso.inv_hom_id_app_assoc]
  rw [← DerivedCategory.Q.map_comp_assoc, ← NatTrans.comp_app, Iso.hom_inv_id]
  simp

omit [HasDerivedCategory A] [HasDerivedCategory B] [HasDerivedCategory C] [HasDerivedCategory A']
  [HasDerivedCategory B'] [HasDerivedCategory C'] in
private lemma map_inv_hom_app_assoc {𝒞 𝒟 ℰ : Type*} [Category* 𝒞] [Category* 𝒟] [Category* ℰ]
    {F G : 𝒞 ⥤ 𝒟} (α : F ≅ G) (H : 𝒟 ⥤ ℰ) (X : 𝒞) {Z : ℰ} (h : H.obj (G.obj X) ⟶ Z) :
    H.map (α.inv.app X) ≫ H.map (α.hom.app X) ≫ h = h := by
  rw [← H.map_comp_assoc, Iso.inv_hom_id_app, H.map_id, Category.id_comp]

omit [HasDerivedCategory A] [HasDerivedCategory B] [HasDerivedCategory C] [HasDerivedCategory A']
  [HasDerivedCategory B'] [HasDerivedCategory C'] in
private lemma map_map_inv_hom_app_assoc {𝒞 𝒟 ℰ 𝒢 : Type*} [Category* 𝒞] [Category* 𝒟]
    [Category* ℰ] [Category* 𝒢] {F G : 𝒞 ⥤ 𝒟} (α : F ≅ G) (H : 𝒟 ⥤ ℰ) (H' : ℰ ⥤ 𝒢) (X : 𝒞)
    {Z : 𝒢} (h : H'.obj (H.obj (G.obj X)) ⟶ Z) :
    H'.map (H.map (α.inv.app X)) ≫ H'.map (H.map (α.hom.app X)) ≫ h = h := by
  rw [← H'.map_comp_assoc, ← H.map_comp, Iso.inv_hom_id_app, H.map_id, H'.map_id, Category.id_comp]

private lemma fac_hom_nat_assoc {𝒜 ℬ : Type*} [Category* 𝒜] [Category* ℬ] [Abelian 𝒜] [Abelian ℬ]
    [HasDerivedCategory 𝒜] [HasDerivedCategory ℬ] (F : 𝒜 ⥤ ℬ) [F.Additive]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F] {P P' : CochainComplex 𝒜 ℤ} (φ : P ⟶ P')
    {Z : DerivedCategory ℬ} (h : DerivedCategory.Q.obj ((F.mapHomologicalComplex _).obj P') ⟶ Z) :
    F.mapDerivedCategory.map (DerivedCategory.Q.map φ) ≫ F.mapDerivedCategoryFactors.hom.app P' ≫ h =
      F.mapDerivedCategoryFactors.hom.app P ≫
        DerivedCategory.Q.map ((F.mapHomologicalComplex _).map φ) ≫ h := by
  have := F.mapDerivedCategoryFactors.hom.naturality φ
  simp only [Functor.comp_map] at this
  rw [reassoc_of% this]

private lemma fac_inv_nat_assoc {𝒜 ℬ : Type*} [Category* 𝒜] [Category* ℬ] [Abelian 𝒜] [Abelian ℬ]
    [HasDerivedCategory 𝒜] [HasDerivedCategory ℬ] (F : 𝒜 ⥤ ℬ) [F.Additive]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F] {P P' : CochainComplex 𝒜 ℤ} (φ : P ⟶ P')
    {Z : DerivedCategory ℬ} (h : F.mapDerivedCategory.obj (DerivedCategory.Q.obj P') ⟶ Z) :
    F.mapDerivedCategoryFactors.inv.app P ≫ F.mapDerivedCategory.map (DerivedCategory.Q.map φ) ≫ h =
      DerivedCategory.Q.map ((F.mapHomologicalComplex _).map φ) ≫
        F.mapDerivedCategoryFactors.inv.app P' ≫ h := by
  have := F.mapDerivedCategoryFactors.inv.naturality φ
  simp only [Functor.comp_map] at this
  rw [← reassoc_of% this]

/-- Derived squares of exact functors are compatible with vertical pasting -/
theorem _root_.solution (c : JK ≅ J ⋙ K) (c' : JK' ≅ J' ⋙ K')
    (σJ : J ⋙ p ≅ u ⋙ J') (σK : K ⋙ x ≅ p ⋙ K') (σJK : JK ⋙ x ≅ u ⋙ JK')
    (hS : σJK.hom = Functor.whiskerRight c.hom x ≫ (Functor.associator _ _ _).hom ≫
      Functor.whiskerLeft J σK.hom ≫ (Functor.associator _ _ _).inv ≫
      Functor.whiskerRight σJ.hom K' ≫ (Functor.associator _ _ _).hom ≫
      Functor.whiskerLeft u c'.inv) (M : DerivedCategory A) :
    (derivedSquareIso σJK).hom.app M =
      x.mapDerivedCategory.map ((derivedNatIso c).hom.app M ≫ (derivedCompIso J K).inv.app M) ≫
        (derivedSquareIso σK).hom.app (J.mapDerivedCategory.obj M) ≫
        K'.mapDerivedCategory.map ((derivedSquareIso σJ).hom.app M) ≫
        (derivedCompIso J' K').hom.app (u.mapDerivedCategory.obj M) ≫
        (derivedNatIso c').inv.app (u.mapDerivedCategory.obj M) := by
  let N4 : J'.mapDerivedCategory ⋙ K'.mapDerivedCategory ⟶ JK'.mapDerivedCategory :=
    (derivedCompIso J' K').hom ≫ (derivedNatIso c').inv
  let τ' : JK.mapDerivedCategory ⋙ x.mapDerivedCategory ⟶
      u.mapDerivedCategory ⋙ JK'.mapDerivedCategory :=
    Functor.whiskerRight ((derivedNatIso c).hom ≫ (derivedCompIso J K).inv) x.mapDerivedCategory ≫
      (Functor.associator _ _ _).hom ≫
      Functor.whiskerLeft J.mapDerivedCategory (derivedSquareIso σK).hom ≫
      (Functor.associator _ _ _).inv ≫
      Functor.whiskerRight (derivedSquareIso σJ).hom K'.mapDerivedCategory ≫
      (Functor.associator _ _ _).hom ≫ Functor.whiskerLeft u.mapDerivedCategory N4
  have key : (derivedSquareIso σJK).hom = τ' := by
    refine Localization.natTrans_ext DerivedCategory.Q (HomologicalComplex.quasiIso A (.up ℤ))
      (fun P ↦ ?_)
    have n2 := (derivedSquareIso σK).hom.naturality (J.mapDerivedCategoryFactors.hom.app P)
    have n4 := N4.naturality (u.mapDerivedCategoryFactors.hom.app P)
    simp only [Functor.comp_map] at n2 n4
    have r2 : (derivedSquareIso σK).hom.app (J.mapDerivedCategory.obj (DerivedCategory.Q.obj P)) =
        x.mapDerivedCategory.map (K.mapDerivedCategory.map (J.mapDerivedCategoryFactors.hom.app P)) ≫
          (derivedSquareIso σK).hom.app (DerivedCategory.Q.obj ((J.mapHomologicalComplex _).obj P)) ≫
          K'.mapDerivedCategory.map (p.mapDerivedCategory.map
            (J.mapDerivedCategoryFactors.inv.app P)) := by
      rw [reassoc_of% n2, ← Functor.map_comp, ← Functor.map_comp, Iso.hom_inv_id_app]
      simp
    have r4 : N4.app (u.mapDerivedCategory.obj (DerivedCategory.Q.obj P)) =
        K'.mapDerivedCategory.map (J'.mapDerivedCategory.map (u.mapDerivedCategoryFactors.hom.app P)) ≫
          N4.app (DerivedCategory.Q.obj ((u.mapHomologicalComplex _).obj P)) ≫
          JK'.mapDerivedCategory.map (u.mapDerivedCategoryFactors.inv.app P) := by
      rw [reassoc_of% n4, ← Functor.map_comp, Iso.hom_inv_id_app]
      simp
    simp only [τ', NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
      Functor.associator_hom_app, Functor.associator_inv_app, Category.id_comp]
    rw [r2, r4]
    simp only [N4, NatTrans.comp_app]
    rw [derivedSquareIso_hom_Q, derivedSquareIso_hom_Q, derivedSquareIso_hom_Q, derivedNatIso_Q,
      derivedCompIso_inv_Q, derivedCompIso_Q, derivedNatIso_inv_Q]
    simp only [Functor.map_comp, Category.assoc, map_inv_hom_app_assoc, map_map_inv_hom_app_assoc,
      Iso.inv_hom_id_app_assoc]
    simp only [fac_inv_nat_assoc]
    erw [Iso.inv_hom_id_app_assoc]
    rw [← Functor.map_comp_assoc x.mapDerivedCategory (DerivedCategory.Q.map _)
      (DerivedCategory.Q.map _), ← DerivedCategory.Q.map_comp]
    erw [fac_hom_nat_assoc x]
    have hm : (Functor.mapHomologicalComplexCompIso (Iso.refl (JK ⋙ x)) (.up ℤ)).hom.app P ≫
        (NatIso.mapHomologicalComplex σJK (.up ℤ)).hom.app P ≫
        (Functor.mapHomologicalComplexCompIso (Iso.refl (u ⋙ JK')) (.up ℤ)).inv.app P =
      (x.mapHomologicalComplex _).map ((NatIso.mapHomologicalComplex c (.up ℤ)).hom.app P ≫
          (Functor.mapHomologicalComplexCompIso (Iso.refl (J ⋙ K)) (.up ℤ)).inv.app P) ≫
        (Functor.mapHomologicalComplexCompIso (Iso.refl (K ⋙ x)) (.up ℤ)).hom.app
          ((J.mapHomologicalComplex _).obj P) ≫
        (NatIso.mapHomologicalComplex σK (.up ℤ)).hom.app ((J.mapHomologicalComplex _).obj P) ≫
        (Functor.mapHomologicalComplexCompIso (Iso.refl (p ⋙ K')) (.up ℤ)).inv.app
          ((J.mapHomologicalComplex _).obj P) ≫
        (K'.mapHomologicalComplex _).map
          ((Functor.mapHomologicalComplexCompIso (Iso.refl (J ⋙ p)) (.up ℤ)).hom.app P ≫
            (NatIso.mapHomologicalComplex σJ (.up ℤ)).hom.app P ≫
            (Functor.mapHomologicalComplexCompIso (Iso.refl (u ⋙ J')) (.up ℤ)).inv.app P) ≫
        (Functor.mapHomologicalComplexCompIso (Iso.refl (J' ⋙ K')) (.up ℤ)).hom.app
          ((u.mapHomologicalComplex _).obj P) ≫
        (NatIso.mapHomologicalComplex c' (.up ℤ)).inv.app ((u.mapHomologicalComplex _).obj P) := by
      ext n
      have hSn := congr_app hS (P.X n)
      simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
        Functor.associator_hom_app, Functor.associator_inv_app, Category.id_comp] at hSn
      change 𝟙 _ ≫ σJK.hom.app (P.X n) ≫ 𝟙 _ =
        x.map (c.hom.app (P.X n) ≫ 𝟙 _) ≫ 𝟙 _ ≫ σK.hom.app (J.obj (P.X n)) ≫ 𝟙 _ ≫
          K'.map (𝟙 _ ≫ σJ.hom.app (P.X n) ≫ 𝟙 _) ≫ 𝟙 _ ≫ c'.inv.app (u.obj (P.X n))
      simp only [Category.id_comp, Category.comp_id]
      exact hSn
    have hm' := congrArg DerivedCategory.Q.map hm
    simp only [Functor.map_comp] at hm'
    rw [reassoc_of% hm']
    simp only [Functor.map_comp, Category.assoc]
  rw [key]
  simp [τ', N4]

end Collage

section Symetrie

variable {A B C D : Type*} [Category* A] [Category* B] [Category* C] [Category* D]
  [Abelian A] [Abelian B] [Abelian C] [Abelian D]
  [HasDerivedCategory A] [HasDerivedCategory B] [HasDerivedCategory C] [HasDerivedCategory D]

end Symetrie

end WeilConjectures.Homological

namespace WeilConjectures.Etale

open WeilConjectures.CurveTrace.FrameClass.DerivedLocal (derivedNatIso derivedCompIso)


section Faisceaux

variable {U P X U' P' X' : Scheme.{0}}
  {j : U ⟶ P}
  [IsOpenImmersion j]
  {jP : P ⟶ X}
  [IsOpenImmersion jP]
  {j' : U' ⟶ P'}
  [IsOpenImmersion j']
  {jP' : P' ⟶ X'}
  [IsOpenImmersion jP']

end Faisceaux

end WeilConjectures.Etale
end

end
