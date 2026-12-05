-- Prove2me | solution 1 for WeilConjectures.Homological.singleFunctorCompHomologyFunctorIso_shift
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T04:28:41.632158+00:00
-- url     : https://prove2.me/submissions/dcdd0a8b-ee67-444c-a35a-999f403fcb3a

import Mathlib
import Theorems.hex_8b.hex_f1.Thm_WeilConjectures_Homological_homologyFunctor_shiftIso_hom_app_Q
import Theorems.hex_ce.hex_8b.Thm_WeilConjectures_Homological_singleFunctors_shiftIso_hom_app
import Theorems.hex_29.hex_7f.Thm_WeilConjectures_Homological_singleObjHomologySelfIso_shift
import Definitions.hex_db.hex_4c.Def_AlgebraicCurve_CurveModel
import Definitions.hex_60.hex_ad.Def_AlgebraicCurve_IsCurveOver
import Definitions.hex_c6.hex_65.Def_AlgebraicCurve_Repartitions
import Definitions.hex_94.hex_b3.Def_AlgebraicGeometry_SmoothProperCurveBase
import Definitions.hex_af.hex_02.Def_WeilConjectures_projectiveSpace

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Homological.singleFunctorCompHomologyFunctorIso_shift`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits HomologicalComplex


namespace WeilConjectures.Homological

variable {C : Type*} [Category* C] [Abelian C]

/-- The identification $H^nS_n\cong\mathrm{id}$ commutes with shifts in the derived category -/
theorem _root_.solution {A : Type*} [Category* A] [Abelian A] [HasDerivedCategory A] (n : ℤ) (W : A) :
    (DerivedCategory.homologyFunctor A n).map
        (((DerivedCategory.singleFunctors A).shiftIso 1 n (n + 1) (by omega)).hom.app W) ≫
      (DerivedCategory.singleFunctorCompHomologyFunctorIso A n).hom.app W =
    ((DerivedCategory.homologyFunctor A 0).shiftIso 1 n (n + 1) (by omega)).hom.app
        ((DerivedCategory.singleFunctor A (n + 1)).obj W) ≫
      (DerivedCategory.singleFunctorCompHomologyFunctorIso A (n + 1)).hom.app W := by
  let K : CochainComplex A ℤ := (HomologicalComplex.single A (ComplexShape.up ℤ) (n + 1)).obj W
  have hQ := homologyFunctor_shiftIso_hom_app_Q (A := A) 1 n (n + 1) (by omega) K
  have hc := singleObjHomologySelfIso_shift n W
  have hn := DerivedCategory.homologyFunctorFactors_hom_naturality
    (((CochainComplex.singleFunctors A).shiftIso 1 n (n + 1) (by omega)).hom.app W) n
  have hs : ∀ k : ℤ, (DerivedCategory.singleFunctorCompHomologyFunctorIso A k).hom.app W =
      (DerivedCategory.homologyFunctorFactors A k).hom.app ((HomologicalComplex.single A (ComplexShape.up ℤ) k).obj W) ≫
        (singleObjHomologySelfIso (ComplexShape.up ℤ) k W).hom := by
    intro k
    simp [DerivedCategory.singleFunctorCompHomologyFunctorIso, DerivedCategory.singleFunctorsPostcompQIso_hom_hom]
    erw [CategoryTheory.Functor.map_id, Category.id_comp, Category.id_comp]
    rfl
  have hQ' : ((DerivedCategory.homologyFunctor A 0).shiftIso 1 n (n + 1) (by omega)).hom.app
        (DerivedCategory.Q.obj K) =
      (DerivedCategory.homologyFunctor A n).map ((Functor.commShiftIso DerivedCategory.Q (1 : ℤ)).inv.app K) ≫
        (DerivedCategory.homologyFunctorFactors A n).hom.app ((shiftFunctor (CochainComplex A ℤ) 1).obj K) ≫
        ((HomologicalComplex.homologyFunctor A (ComplexShape.up ℤ) 0).shiftIso 1 n (n + 1) (by omega)).hom.app K ≫
        (DerivedCategory.homologyFunctorFactors A (n + 1)).inv.app K := by
    rw [← cancel_epi ((DerivedCategory.homologyFunctor A n).map
      ((Functor.commShiftIso DerivedCategory.Q (1 : ℤ)).hom.app K)), hQ, ← Functor.map_comp_assoc,
      Iso.hom_inv_id_app, CategoryTheory.Functor.map_id, Category.id_comp]
  rw [singleFunctors_shiftIso_hom_app, hs, hs, Functor.map_comp, Category.assoc]
  erw [reassoc_of% hn, hQ']
  simp only [Category.assoc]
  congr 2
  erw [Iso.inv_hom_id_app_assoc]
  exact hc

end WeilConjectures.Homological
end

end
