-- Prove2me | solution 1 for WeilConjectures.Homological.derivedHomologyNatIso_shift_Q
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T21:59:45.061722+00:00
-- url     : https://prove2.me/submissions/6c14af99-13c9-4ee0-b421-79547c645414

import Mathlib
import Theorems.hex_9b.hex_a6.Thm_WeilConjectures_Homological_cochainHomologyNatIso_shift
import Theorems.hex_80.hex_ba.Thm_WeilConjectures_Homological_derivedHomologyNatIso_hom_Q
import Theorems.hex_8b.hex_f1.Thm_WeilConjectures_Homological_homologyFunctor_shiftIso_hom_app_Q
import Definitions.hex_bf.hex_01.Def_AlgebraicCurve_AdelicIndex
import Definitions.hex_3c.hex_0e.Def_AlgebraicCurve_Correspondence
import Definitions.hex_23.hex_e2.Def_AlgebraicCurve_FunctionFieldWeilPairingDivisorial
import Definitions.hex_23.hex_31.Def_AlgebraicGeometry_ModulesProjPresentation
import Definitions.hex_e9.hex_c1.Def_AlgebraicGeometry_TwoAffineOpenCover
import Definitions.hex_9e.hex_0b.Def_ModularCurve_CanonicalDivisor
import Definitions.hex_59.hex_68.Def_WeilConjectures_zetaFunction

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Homological.derivedHomologyNatIso_shift_Q`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory CategoryTheory.Limits



open private WeilConjectures.PoincareDuality.TraceFK.derivedHomologyNatIso from Definitions.hex_b8.hex_6f.Def_WeilConjectures_PoincareDuality_TraceFKExactHomologyNat

namespace WeilConjectures.Homological

section Complexes

variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
  (F : A ⥤ B) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]


end Complexes

section Derived

variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
  [HasDerivedCategory A] [HasDerivedCategory B]

local notation "dHN" => WeilConjectures.PoincareDuality.TraceFK.derivedHomologyNatIso

omit [Abelian B] [HasDerivedCategory A] [HasDerivedCategory B] in
private lemma chainH {P₀ P₁ P₂ P₃ P₄ P₅ P₆ P₇ R₁ R₂ R₃ R₄ R₆ R₇ : B} (h1 : P₀ ⟶ P₁) (h2 : P₁ ⟶ P₂)
    (sI : P₂ ⟶ P₃) (Hμ : P₃ ⟶ P₄) (ff' : P₄ ⟶ P₅) (c' : P₅ ⟶ P₆) (Fff' : P₆ ⟶ P₇) (Hμn : P₂ ⟶ R₁)
    (sIq : R₁ ⟶ P₄) (Hμ' : P₀ ⟶ R₂) (HQF : R₂ ⟶ R₃) (HQcs : R₃ ⟶ R₁) (ffa : R₃ ⟶ R₄)
    (sCB : R₄ ⟶ P₅) (ffinv' : P₅ ⟶ P₄) (ffa2 : R₂ ⟶ R₆) (HcF : R₆ ⟶ R₄) (cHa : R₆ ⟶ R₇)
    (FsC : R₇ ⟶ P₆) (f2 : Hμn ≫ sIq = sI ≫ Hμ) (f1H : h1 ≫ h2 ≫ Hμn = Hμ' ≫ HQF ≫ HQcs)
    (f3 : HQcs ≫ sIq = ffa ≫ sCB ≫ ffinv') (fc : ffinv' ≫ ff' = 𝟙 P₅)
    (f5 : HQF ≫ ffa = ffa2 ≫ HcF) (f6 : cHa ≫ FsC = HcF ≫ sCB ≫ c') :
    h1 ≫ h2 ≫ sI ≫ Hμ ≫ ff' ≫ c' ≫ Fff' = Hμ' ≫ ffa2 ≫ cHa ≫ FsC ≫ Fff' := by
  rw [← reassoc_of% f2, reassoc_of% f1H, reassoc_of% f3, reassoc_of% fc, reassoc_of% f5,
    reassoc_of% f6]

/-- $H^aD(F)\cong FH^a$ commutes with shifts, on the image of a complex -/
theorem _root_.solution (F : A ⥤ B) [F.Additive] [PreservesFiniteLimits F]
    [PreservesFiniteColimits F] (n a a' : ℤ) (h : n + a = a') (K : CochainComplex A ℤ) :
    (DerivedCategory.homologyFunctor B a).map
        ((F.mapDerivedCategory.commShiftIso n).hom.app (DerivedCategory.Q.obj K)) ≫
      ((DerivedCategory.homologyFunctor B 0).shiftIso n a a' h).hom.app
        (F.mapDerivedCategory.obj (DerivedCategory.Q.obj K)) ≫
      (dHN F a').hom.app (DerivedCategory.Q.obj K) =
    (dHN F a).hom.app ((DerivedCategory.Q.obj K)⟦n⟧) ≫
      F.map (((DerivedCategory.homologyFunctor A 0).shiftIso n a a' h).hom.app
        (DerivedCategory.Q.obj K)) := by
  rw [← cancel_epi ((DerivedCategory.homologyFunctor B a).map
    (F.mapDerivedCategory.map ((DerivedCategory.Q.commShiftIso n).hom.app K)))]
  have f7 := (dHN F a).hom.naturality ((DerivedCategory.Q.commShiftIso n).hom.app K)
  simp only [Functor.comp_map] at f7
  rw [reassoc_of% f7, ← F.map_comp, homologyFunctor_shiftIso_hom_app_Q]
  have f1 := NatTrans.shift_app_comm F.mapDerivedCategoryFactors.hom n K
  simp only [Functor.commShiftIso_comp_hom_app, Category.assoc] at f1
  have f2 := ((DerivedCategory.homologyFunctor B 0).shiftIso n a a' h).hom.naturality
    (F.mapDerivedCategoryFactors.hom.app K)
  simp only [Functor.comp_map] at f2
  rw [derivedHomologyNatIso_hom_Q F a' K, derivedHomologyNatIso_hom_Q F a (K⟦n⟧)]
  have hR : F.map ((DerivedCategory.homologyFunctorFactors A a).inv.app (K⟦n⟧)) ≫
      F.map ((DerivedCategory.homologyFunctorFactors A a).hom.app (K⟦n⟧) ≫
        ((HomologicalComplex.homologyFunctor A (.up ℤ) 0).shiftIso n a a' h).hom.app K ≫
        (DerivedCategory.homologyFunctorFactors A a').inv.app K) =
      F.map (((HomologicalComplex.homologyFunctor A (.up ℤ) 0).shiftIso n a a' h).hom.app K) ≫
        F.map ((DerivedCategory.homologyFunctorFactors A a').inv.app K) := by
    rw [← F.map_comp, ← F.map_comp, Iso.inv_hom_id_app_assoc]
  simp only [Category.assoc]
  rw [hR]
  have f1H := congrArg (DerivedCategory.homologyFunctor B a).map f1
  simp only [Functor.map_comp] at f1H
  have f3 := homologyFunctor_shiftIso_hom_app_Q (A := B) n a a' h ((F.mapHomologicalComplex _).obj K)
  have f5 := (DerivedCategory.homologyFunctorFactors B a).hom.naturality
    (((F.mapHomologicalComplex (.up ℤ)).commShiftIso n).hom.app K)
  simp only [Functor.comp_map] at f5
  have f6 := cochainHomologyNatIso_shift F n a a' h K
  exact chainH _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ f2 f1H f3
    (Iso.inv_hom_id_app (DerivedCategory.homologyFunctorFactors B a') _) f5 f6

end Derived

section Plus

variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
  [HasDerivedCategory A] [HasDerivedCategory B]


end Plus

end WeilConjectures.Homological
end

end
