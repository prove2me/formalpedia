-- Prove2me | solution 1 for WeilConjectures.Homological.mapDerivedCategorySingleFunctor_shift
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T03:28:10.107594+00:00
-- url     : https://prove2.me/submissions/ad5b2c5b-ab9f-4e6b-aab3-40ca4a1a4d0a

import Mathlib
import Theorems.hex_52.hex_bb.Thm_WeilConjectures_Homological_mapDerivedCategorySingleFunctor_hom_app
import Theorems.hex_ce.hex_8b.Thm_WeilConjectures_Homological_singleFunctors_shiftIso_hom_app
import Theorems.hex_59.hex_d9.Thm_WeilConjectures_Homological_singleMapHomologicalComplex_shift
import Definitions.hex_bf.hex_01.Def_AlgebraicCurve_AdelicIndex
import Definitions.hex_3c.hex_0e.Def_AlgebraicCurve_Correspondence
import Definitions.hex_db.hex_4c.Def_AlgebraicCurve_CurveModel
import Definitions.hex_23.hex_e2.Def_AlgebraicCurve_FunctionFieldWeilPairingDivisorial
import Definitions.hex_60.hex_ad.Def_AlgebraicCurve_IsCurveOver
import Definitions.hex_23.hex_31.Def_AlgebraicGeometry_ModulesProjPresentation
import Definitions.hex_94.hex_b3.Def_AlgebraicGeometry_SmoothProperCurveBase
import Definitions.hex_e9.hex_c1.Def_AlgebraicGeometry_TwoAffineOpenCover
import Definitions.hex_9e.hex_0b.Def_ModularCurve_CanonicalDivisor
import Definitions.hex_af.hex_02.Def_WeilConjectures_projectiveSpace
import Definitions.hex_59.hex_68.Def_WeilConjectures_zetaFunction

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Homological.mapDerivedCategorySingleFunctor_shift`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory CategoryTheory.Limits


namespace WeilConjectures.Homological

section Complexes

variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
  (F : A ⥤ B) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]


end Complexes

section Derived

variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
  [HasDerivedCategory A] [HasDerivedCategory B]


omit [Abelian A] [Abelian B] [HasDerivedCategory A] [HasDerivedCategory B] in
private lemma chainS1 {E : Type*} [Category* E] {U₀ U₁ U₂ V₁ V₂ W₁ W₂ W₃ W₄ Z₁ Z₂ Z₃ : E}
    (x₁ : U₀ ⟶ U₁) (x₁' : U₁ ⟶ U₀) (y : U₀ ⟶ U₂) (μa : U₂ ⟶ V₁) (qa : V₁ ⟶ V₂) (csD : U₁ ⟶ W₁)
    (μn : W₁ ⟶ W₂) (qsn : W₂ ⟶ W₃) (qi : W₃ ⟶ W₄) (qb : W₄ ⟶ V₂) (μK : U₀ ⟶ Z₁) (qφ : Z₁ ⟶ V₁)
    (qφc : Z₁ ⟶ Z₂) (qc : Z₂ ⟶ W₂) (qsn' : Z₂ ⟶ Z₃) (qc₂ : Z₃ ⟶ W₃) (qb' : Z₃ ⟶ V₂)
    (h1 : x₁ ≫ x₁' = 𝟙 U₀) (h2 : y ≫ μa = μK ≫ qφ) (h3 : qφ ≫ qa = qφc ≫ qsn' ≫ qb')
    (h4 : x₁ ≫ csD ≫ μn = μK ≫ qφc ≫ qc) (h5 : qsn' ≫ qc₂ = qc ≫ qsn) (h6 : qc₂ ≫ qi ≫ qb = qb') :
    x₁ ≫ x₁' ≫ y ≫ μa ≫ qa = x₁ ≫ csD ≫ μn ≫ qsn ≫ qi ≫ qb := by
  rw [reassoc_of% h1, reassoc_of% h2, h3, reassoc_of% h4, ← reassoc_of% h5, h6]

/-- $D(F)(X[-a])\cong(FX)[-a]$ commutes with shifts -/
theorem _root_.solution (F : A ⥤ B) [F.Additive] [PreservesFiniteLimits F]
    [PreservesFiniteColimits F] (n a a' : ℤ) (h : n + a = a') (X : A) :
    F.mapDerivedCategory.map (((DerivedCategory.singleFunctors A).shiftIso n a a' h).hom.app X) ≫
        (F.mapDerivedCategorySingleFunctor a).hom.app X =
      (F.mapDerivedCategory.commShiftIso n).hom.app ((DerivedCategory.singleFunctor A a').obj X) ≫
        ((F.mapDerivedCategorySingleFunctor a').hom.app X)⟦n⟧' ≫
        ((DerivedCategory.singleFunctors B).shiftIso n a a' h).hom.app (F.obj X) := by
  let K := (HomologicalComplex.single A (.up ℤ) a').obj X
  rw [singleFunctors_shiftIso_hom_app, singleFunctors_shiftIso_hom_app,
    mapDerivedCategorySingleFunctor_hom_app, mapDerivedCategorySingleFunctor_hom_app]
  rw [← cancel_epi (F.mapDerivedCategory.map ((DerivedCategory.Q.commShiftIso n).hom.app K))]
  have h1 : F.mapDerivedCategory.map ((DerivedCategory.Q.commShiftIso n).hom.app K) ≫
      F.mapDerivedCategory.map ((DerivedCategory.Q.commShiftIso n).inv.app K) = 𝟙 _ := by
    rw [← Functor.map_comp, Iso.hom_inv_id_app, CategoryTheory.Functor.map_id]
  have h2 := F.mapDerivedCategoryFactors.hom.naturality
    (((CochainComplex.singleFunctors A).shiftIso n a a' h).hom.app X)
  simp only [Functor.comp_map] at h2
  have h3 := congrArg DerivedCategory.Q.map (singleMapHomologicalComplex_shift F n a a' h X)
  simp only [Functor.map_comp] at h3
  have h4 := NatTrans.shift_app_comm F.mapDerivedCategoryFactors.hom n K
  simp only [Functor.commShiftIso_comp_hom_app, Category.assoc] at h4
  have h5 := (DerivedCategory.Q.commShiftIso n).hom.naturality
    ((HomologicalComplex.singleMapHomologicalComplex F (.up ℤ) a').hom.app X)
  simp only [Functor.comp_map] at h5
  have h6 : (DerivedCategory.Q.commShiftIso n).hom.app
        ((HomologicalComplex.single B (.up ℤ) a').obj (F.obj X)) ≫
      (DerivedCategory.Q.commShiftIso n).inv.app
        ((HomologicalComplex.single B (.up ℤ) a').obj (F.obj X)) ≫
      DerivedCategory.Q.map (((CochainComplex.singleFunctors B).shiftIso n a a' h).hom.app (F.obj X)) =
      DerivedCategory.Q.map (((CochainComplex.singleFunctors B).shiftIso n a a' h).hom.app (F.obj X)) :=
    Iso.hom_inv_id_app_assoc _ _ _
  simp only [Functor.map_comp, Category.assoc]
  exact chainS1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 h5 h6

end Derived

section Plus

variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
  [HasDerivedCategory A] [HasDerivedCategory B]


end Plus

end WeilConjectures.Homological
end

end
