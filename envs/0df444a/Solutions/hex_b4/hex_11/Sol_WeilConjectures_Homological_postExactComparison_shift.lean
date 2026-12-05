-- Prove2me | solution 1 for WeilConjectures.Homological.postExactComparison_shift
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T21:45:26.402845+00:00
-- url     : https://prove2.me/submissions/2120018f-40a5-4b0d-a40d-8fe7766fdf8b

import Mathlib
import Theorems.hex_9b.hex_8e.Thm_WeilConjectures_Homological_mapHomotopyCategoryPlusCompIso_refl_inv_app
import Theorems.hex_d5.hex_8a.Thm_WeilConjectures_Homological_postExactComparison_fac
import Theorems.hex_02.hex_d4.Thm_WeilConjectures_Homological_pullFactors_inv_shift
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
# Solution of `WeilConjectures.Homological.postExactComparison_shift`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory CategoryTheory.Limits
open WeilConjectures.TraceFormula.Additivity (pullPlus pullFactors Fh shiftUnit shiftUnit_app rfShift rfShift_fac rfShift_fac_assoc)

namespace WeilConjectures.Homological

variable {A C D : Type*} [Category* A] [Category* C] [Category* D] [Abelian A] [Abelian C] [Abelian D]

variable [HasDerivedCategory A] [HasDerivedCategory C] [HasDerivedCategory D] [EnoughInjectives A]
  (P : A ⥤ C) (L : C ⥤ D) [P.Additive] [L.Additive] [PreservesFiniteLimits L]
  [PreservesFiniteColimits L]

/-- The post-exact comparison commutes with the shift steps -/
theorem _root_.solution (K : DerivedCategory.Plus A) :
    (postExactComparison P L).app (K⟦(1 : ℤ)⟧) ≫ (pullPlus L).map ((rfShift P).app K) ≫
        ((pullPlus L).commShiftIso (1 : ℤ)).hom.app (P.rightDerivedFunctorPlus.obj K) =
      (rfShift (P ⋙ L)).app K ≫ ((postExactComparison P L).app K)⟦(1 : ℤ)⟧' := by
  have key : Functor.whiskerLeft (shiftFunctor (DerivedCategory.Plus A) (1 : ℤ))
        (postExactComparison P L) ≫ (Functor.associator _ _ _).inv ≫
      Functor.whiskerRight (rfShift P) (pullPlus L) ≫ (Functor.associator _ _ _).hom ≫
      Functor.whiskerLeft P.rightDerivedFunctorPlus ((pullPlus L).commShiftIso (1 : ℤ)).hom ≫
      (Functor.associator _ _ _).inv =
      rfShift (P ⋙ L) ≫ Functor.whiskerRight (postExactComparison P L)
        (shiftFunctor (DerivedCategory.Plus D) (1 : ℤ)) := by
    refine (shiftFunctor (DerivedCategory.Plus A) (1 : ℤ) ⋙
      (P ⋙ L).rightDerivedFunctorPlus).hom_ext_of_isLeftKanExtension (shiftUnit (P ⋙ L)) _ _
      (NatTrans.ext (funext fun K' ↦ ?_))
    simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app,
      Functor.associator_hom_app, Functor.associator_inv_app, Category.id_comp, Category.comp_id]
    have hψ := (postExactComparison P L).naturality
      ((DerivedCategory.Plus.Qh.commShiftIso (1 : ℤ)).hom.app K')
    simp only [Functor.comp_map] at hψ
    have hc := ((pullPlus L).commShiftIso (1 : ℤ)).hom.naturality
      (P.rightDerivedFunctorPlusUnit.app K')
    simp only [Functor.comp_map] at hc
    have e1 : (shiftUnit (P ⋙ L)).app K' ≫ (rfShift (P ⋙ L)).app (DerivedCategory.Plus.Qh.obj K') ≫
        ((postExactComparison P L).app (DerivedCategory.Plus.Qh.obj K'))⟦(1 : ℤ)⟧' =
        ((Fh (P ⋙ L)).commShiftIso (1 : ℤ)).hom.app K' ≫
          ((pullFactors L).inv.app (P.mapHomotopyCategoryPlus.obj K'))⟦(1 : ℤ)⟧' ≫
          ((pullPlus L).map (P.rightDerivedFunctorPlusUnit.app K'))⟦(1 : ℤ)⟧' := by
      rw [rfShift_fac_assoc, ← Functor.map_comp, postExactComparison_fac,
        mapHomotopyCategoryPlusCompIso_refl_inv_app]
      erw [CategoryTheory.Functor.map_id, Category.id_comp]
      rw [Functor.map_comp]
    have e2 : (shiftUnit (P ⋙ L)).app K' ≫
        (postExactComparison P L).app ((DerivedCategory.Plus.Qh.obj K')⟦(1 : ℤ)⟧) ≫
        (pullPlus L).map ((rfShift P).app (DerivedCategory.Plus.Qh.obj K')) ≫
        ((pullPlus L).commShiftIso (1 : ℤ)).hom.app
          (P.rightDerivedFunctorPlus.obj (DerivedCategory.Plus.Qh.obj K')) =
        (pullFactors L).inv.app (P.mapHomotopyCategoryPlus.obj (K'⟦(1 : ℤ)⟧)) ≫
          (pullPlus L).map (((Fh P).commShiftIso (1 : ℤ)).hom.app K') ≫
          ((pullPlus L).commShiftIso (1 : ℤ)).hom.app
            (DerivedCategory.Plus.Qh.obj (P.mapHomotopyCategoryPlus.obj K')) ≫
          ((pullPlus L).map (P.rightDerivedFunctorPlusUnit.app K'))⟦(1 : ℤ)⟧' := by
      rw [shiftUnit_app, Category.assoc, reassoc_of% hψ,
        reassoc_of% (postExactComparison_fac P L (K'⟦(1 : ℤ)⟧)),
        mapHomotopyCategoryPlusCompIso_refl_inv_app]
      erw [CategoryTheory.Functor.map_id, Category.id_comp]
      rw [← (pullPlus L).map_comp_assoc, ← (pullPlus L).map_comp_assoc]
      erw [← shiftUnit_app, rfShift_fac]
      rw [Functor.map_comp, Category.assoc]
      erw [hc]
      rfl
    rw [e1, e2, reassoc_of% (pullFactors_inv_shift P L K')]
  have := congr_app key K
  simpa using this

end WeilConjectures.Homological
end

end
