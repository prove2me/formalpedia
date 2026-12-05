-- Prove2me | solution 1 for WeilConjectures.TraceFormula.Proj.psiZ_comm
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T19:16:27.92372+00:00
-- url     : https://prove2.me/submissions/53f7d343-1513-4a07-90b0-224f2f0ace00

import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
import Mathlib.CategoryTheory.Abelian.Injective.Ext
import Definitions.hex_1c.hex_66.Def_WeilConjectures_TraceFormula_ExactFunctorExtClass

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.TraceFormula.Proj.psiZ_comm`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits Abelian CochainComplex HomComplex DerivedCategory

namespace WeilConjectures.TraceFormula.Proj

universe w w' u u' v v'

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory C]
  {D : Type u'} [Category.{v'} D] [Abelian D] [HasDerivedCategory D]
  (G : C ⥤ D) [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]

section Extend

variable {ι ι' : Type*}
  {c : ComplexShape ι}
  {K : HomologicalComplex C c}
  {L : HomologicalComplex D c}
  (ψ : (G.mapHomologicalComplex c).obj K ⟶ L)

end Extend

section ExtMk

variable {Y : C} (R : InjectiveResolution Y) (R' : InjectiveResolution (G.obj Y))
  (ψ : (G.mapHomologicalComplex _).obj R.cocomplex ⟶ R'.cocomplex)
  (hψ : G.map (R.ι.f 0) ≫ ψ.f 0 = R'.ι.f 0)

omit [HasDerivedCategory C] [HasDerivedCategory D] [PreservesFiniteLimits G]
  [PreservesFiniteColimits G] in
include hψ in
/-- Compatibility of a map of resolutions with the augmentations -/
theorem _root_.solution : (G.mapCochainComplexSingleFunctor 0).inv.app Y ≫
    (G.mapHomologicalComplex _).map R.ι' ≫ ψZ G R R' ψ = R'.ι' := by
  apply HomologicalComplex.from_single_hom_ext
  have h0 := extendMapG_f G ComplexShape.embeddingUpNat ψ (i := 0) (i' := 0) rfl
  simp only [HomologicalComplex.comp_f, Functor.mapHomologicalComplex_map_f, h0,
    InjectiveResolution.ι'_f_zero]
  have e1 : ((G.mapCochainComplexSingleFunctor 0).inv.app Y).f 0 ≫
      G.map (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 Y).hom =
      (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (G.obj Y)).hom := by
    simp [Functor.mapCochainComplexSingleFunctor, CochainComplex.singleFunctor,
      CochainComplex.singleFunctors, HomologicalComplex.singleMapHomologicalComplex_inv_app_self]
  have e2 : G.map (R.cochainComplexXIso 0 0 (by simp)).inv ≫
      G.map (HomologicalComplex.extendXIso R.cocomplex ComplexShape.embeddingUpNat
        (i := 0) (i' := 0) (by simp)).hom = 𝟙 _ := by
    rw [← G.map_comp]
    simp [InjectiveResolution.cochainComplexXIso]
  simp only [Functor.map_comp, Category.assoc]
  rw [reassoc_of% e2, reassoc_of% hψ, ← reassoc_of% e1]
  rfl

end ExtMk

end WeilConjectures.TraceFormula.Proj
end

end
