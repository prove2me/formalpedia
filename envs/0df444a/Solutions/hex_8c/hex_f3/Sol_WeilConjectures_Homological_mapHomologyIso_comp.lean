-- Prove2me | solution 1 for WeilConjectures.Homological.mapHomologyIso_comp
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T03:27:04.230657+00:00
-- url     : https://prove2.me/submissions/cd53f957-9543-4932-b33e-a4cfa538f386

import Mathlib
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
# Solution of `WeilConjectures.Homological.mapHomologyIso_comp`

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

section ShortComplexComp

variable {C D E : Type*} [Category* C] [Category* D] [Category* E] [Abelian C] [Abelian D] [Abelian E]
  (F : C ⥤ D) (G : D ⥤ E) [F.Additive] [G.Additive]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [PreservesFiniteLimits G] [PreservesFiniteColimits G]

omit [Abelian C] [Abelian D] [Abelian E] [F.Additive] [G.Additive] [PreservesFiniteLimits F]
  [PreservesFiniteColimits F] [PreservesFiniteLimits G] [PreservesFiniteColimits G] in
private lemma aux2 {P : E} {H K : C} {Z' : D} (i1 i1' : P ≅ G.obj (F.obj H)) (h : i1'.hom = i1.hom)
    (iF : Z' ≅ F.obj H) (js : H ≅ K) :
    (i1 ≪≫ (F ⋙ G).mapIso js).hom =
      (i1' ≪≫ G.mapIso iF.symm).hom ≫ G.map (iF ≪≫ F.mapIso js).hom := by
  rw [Iso.trans_hom, Iso.trans_hom, h]
  simp [← G.map_comp_assoc]

/-- Homology comparison for a composite of exact functors on short complexes -/
theorem _root_.solution (S : ShortComplex C) :
    (S.mapHomologyIso (F ⋙ G)).hom =
      ((S.map F).mapHomologyIso G).hom ≫ G.map (S.mapHomologyIso F).hom := by
  have h1 := congrArg Iso.hom
    (ShortComplex.LeftHomologyData.mapHomologyIso_eq S.leftHomologyData (F ⋙ G))
  have h2 := congrArg Iso.hom
    (ShortComplex.LeftHomologyData.mapHomologyIso_eq (S.leftHomologyData.map F) G)
  have h3 := congrArg (fun i ↦ G.map i.hom)
    (ShortComplex.LeftHomologyData.mapHomologyIso_eq S.leftHomologyData F)
  have hc : ((S.leftHomologyData.map F).map G).cyclesIso.hom =
      (S.leftHomologyData.map (F ⋙ G)).cyclesIso.hom := by
    refine (cancel_mono (S.leftHomologyData.map (F ⋙ G)).i).1 ?_
    erw [ShortComplex.LeftHomologyData.cyclesIso_hom_comp_i,
      ShortComplex.LeftHomologyData.cyclesIso_hom_comp_i]
    rfl
  have hH : ((S.leftHomologyData.map F).map G).homologyIso.hom =
      (S.leftHomologyData.map (F ⋙ G)).homologyIso.hom := by
    refine (cancel_epi (S.map (F ⋙ G)).homologyπ).1 ?_
    erw [ShortComplex.LeftHomologyData.homologyπ_comp_homologyIso_hom,
      ShortComplex.LeftHomologyData.homologyπ_comp_homologyIso_hom, hc]
    rfl
  refine h1.trans (Eq.trans ?_ (congrArg₂ (· ≫ ·) h2 h3).symm)
  exact aux2 F G (S.leftHomologyData.map (F ⋙ G)).homologyIso
    ((S.leftHomologyData.map F).map G).homologyIso hH (S.leftHomologyData.map F).homologyIso
    S.leftHomologyData.homologyIso.symm

end ShortComplexComp

section Cochain

variable {C D E : Type*} [Category* C] [Category* D] [Category* E] [Abelian C] [Abelian D] [Abelian E]


end Cochain

section Derived

variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
  [HasDerivedCategory A] [HasDerivedCategory B]


end Derived

section DerivedFun

variable {A B C : Type*} [Category* A] [Category* B] [Category* C] [Abelian A] [Abelian B] [Abelian C]
  [HasDerivedCategory A] [HasDerivedCategory B] [HasDerivedCategory C]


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
