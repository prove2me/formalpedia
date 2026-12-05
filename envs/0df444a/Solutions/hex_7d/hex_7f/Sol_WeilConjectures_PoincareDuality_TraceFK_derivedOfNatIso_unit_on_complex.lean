-- Prove2me | solution 1 for WeilConjectures.PoincareDuality.TraceFK.derivedOfNatIso_unit_on_complex
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T07:33:37.894181+00:00
-- url     : https://prove2.me/submissions/34f2d7f1-da9b-4c81-a088-cdf82cd6d0f9

import Mathlib
import Definitions.hex_f5.hex_c3.Def_WeilConjectures_PoincareDuality_TraceFKDerivedExactNat

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.PoincareDuality.TraceFK.derivedOfNatIso_unit_on_complex`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits DerivedCategory
namespace WeilConjectures.PoincareDuality.TraceFK

section ChangeFunctor

variable {A C : Type*} [Category* A] [Category* C] [Abelian A] [Abelian C]
  [HasDerivedCategory A] [HasDerivedCategory C] [EnoughInjectives A]
  {S T : A ⥤ C} [S.Additive] [T.Additive]

theorem derivedOfNatIso_homotopy_readback
    (a : S ≅ T) (L : CochainComplex.Plus A) :
    let h := (Functor.mapHomotopyCategoryPlusCompIso (Functor.leftUnitor S)).symm ≪≫
      Functor.mapHomotopyCategoryPlusCompIso (Functor.leftUnitor S ≪≫ a)
    h.hom.app ((HomotopyCategory.Plus.quotient A).obj L) =
      (HomotopyCategory.Plus.quotient C).map
        (ObjectProperty.homMk
          (X := S.mapCochainComplexPlus.obj L)
          (Y := T.mapCochainComplexPlus.obj L)
          ((NatTrans.mapHomologicalComplex a.hom (ComplexShape.up ℤ)).app L.obj)) := by
  intro h
  ext : 1
  change (HomotopyCategory.quotient C (ComplexShape.up ℤ)).map
      ((Functor.mapHomologicalComplexCompIso (Functor.leftUnitor S)
        (ComplexShape.up ℤ)).app L.obj).inv ≫
    (HomotopyCategory.quotient C (ComplexShape.up ℤ)).map
      ((Functor.mapHomologicalComplexCompIso (Functor.leftUnitor S ≪≫ a)
        (ComplexShape.up ℤ)).app L.obj).hom =
    (HomotopyCategory.quotient C (ComplexShape.up ℤ)).map
      ((NatTrans.mapHomologicalComplex a.hom (ComplexShape.up ℤ)).app L.obj)
  rw [← Functor.map_comp]
  congr 1
  ext i
  simp [Functor.mapHomologicalComplexCompIso]
  exact Category.id_comp _

/-- The derived isomorphism of isomorphic functors on complexes -/
theorem _root_.solution
    (a : S ≅ T) (L : CochainComplex.Plus A) :
    S.rightDerivedFunctorPlusUnit.app ((HomotopyCategory.Plus.quotient A).obj L) ≫
        (rightDerivedOfNatIso a).hom.app (DerivedCategory.Plus.Q.obj L) =
      DerivedCategory.Plus.Q.map
        (ObjectProperty.homMk
          (X := S.mapCochainComplexPlus.obj L)
          (Y := T.mapCochainComplexPlus.obj L)
          ((NatTrans.mapHomologicalComplex a.hom (ComplexShape.up ℤ)).app L.obj)) ≫
        T.rightDerivedFunctorPlusUnit.app ((HomotopyCategory.Plus.quotient A).obj L) := by
  let h := (Functor.mapHomotopyCategoryPlusCompIso (Functor.leftUnitor S)).symm ≪≫
    Functor.mapHomotopyCategoryPlusCompIso (Functor.leftUnitor S ≪≫ a)
  have hf := Functor.rightDerivedNatTrans_app
    S.rightDerivedFunctorPlus T.rightDerivedFunctorPlus
    S.rightDerivedFunctorPlusUnit T.rightDerivedFunctorPlusUnit
    (HomotopyCategory.Plus.quasiIso A)
    (Functor.isoWhiskerRight h DerivedCategory.Plus.Qh).hom
    ((HomotopyCategory.Plus.quotient A).obj L)
  change S.rightDerivedFunctorPlusUnit.app _ ≫
      (rightDerivedOfNatIso a).hom.app _ =
    DerivedCategory.Plus.Qh.map (h.hom.app ((HomotopyCategory.Plus.quotient A).obj L)) ≫
      T.rightDerivedFunctorPlusUnit.app _ at hf
  rw [derivedOfNatIso_homotopy_readback a L] at hf
  exact hf

end ChangeFunctor

end WeilConjectures.PoincareDuality.TraceFK
end

end
