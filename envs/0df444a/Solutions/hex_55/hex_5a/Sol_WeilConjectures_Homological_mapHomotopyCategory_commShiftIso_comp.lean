-- Prove2me | solution 1 for WeilConjectures.Homological.mapHomotopyCategory_commShiftIso_comp
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:49:26.660349+00:00
-- url     : https://prove2.me/submissions/2a890af6-abd2-4e79-9a4e-caf8f7f6cc6c

import Mathlib
import Theorems.hex_af.hex_d4.Thm_WeilConjectures_Homological_mapHomotopyCategory_comp_map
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
# Solution of `WeilConjectures.Homological.mapHomotopyCategory_commShiftIso_comp`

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

variable {A C D : Type*} [Category* A] [Category* C] [Category* D] [Abelian A] [Abelian C] [Abelian D]

/-- Commutation with shifts of a composite on homotopy categories -/
theorem _root_.solution (P : A ⥤ C) (L : C ⥤ D) [P.Additive]
    [L.Additive] (a : ℤ) (X : HomotopyCategory A (.up ℤ)) :
    (L.mapHomotopyCategory _).map (((P.mapHomotopyCategory _).commShiftIso a).hom.app X) ≫
        ((L.mapHomotopyCategory _).commShiftIso a).hom.app ((P.mapHomotopyCategory _).obj X) =
      (((P ⋙ L).mapHomotopyCategory _).commShiftIso a).hom.app X := by
  obtain ⟨Y, rfl⟩ := HomotopyCategory.quotient_obj_surjective X
  have eP := NatTrans.shift_app_comm (P.mapHomotopyCategoryFactors (.up ℤ)).hom a Y
  have eL := NatTrans.shift_app_comm (L.mapHomotopyCategoryFactors (.up ℤ)).hom a
    ((P.mapHomologicalComplex _).obj Y)
  have eG := NatTrans.shift_app_comm ((P ⋙ L).mapHomotopyCategoryFactors (.up ℤ)).hom a Y
  simp only [Functor.commShiftIso_comp_hom_app, Functor.mapHomotopyCategoryFactors,
    Quotient.lift.isLift_hom] at eP eL eG
  erw [CategoryTheory.Functor.map_id, Category.comp_id, Category.id_comp] at eP eL eG
  have hc : (L.mapHomologicalComplex (.up ℤ)).map
        (((P.mapHomologicalComplex (.up ℤ)).commShiftIso a).hom.app Y) ≫
      ((L.mapHomologicalComplex (.up ℤ)).commShiftIso a).hom.app ((P.mapHomologicalComplex _).obj Y) =
      (((P ⋙ L).mapHomologicalComplex (.up ℤ)).commShiftIso a).hom.app Y := by
    ext i; simp; rfl
  rw [← cancel_epi (((P ⋙ L).mapHomotopyCategory _).map
    (((HomotopyCategory.quotient A (.up ℤ)).commShiftIso a).hom.app Y)), eG,
    ← mapHomotopyCategory_comp_map, ← Functor.map_comp_assoc]
  erw [eP]
  rw [Functor.map_comp, Category.assoc]
  erw [eL]
  rw [← hc, Functor.map_comp, Category.assoc]
  rfl

variable [HasDerivedCategory A] [HasDerivedCategory C] [HasDerivedCategory D] [EnoughInjectives A]
  (P : A ⥤ C) (L : C ⥤ D) [P.Additive] [L.Additive] [PreservesFiniteLimits L]
  [PreservesFiniteColimits L]

end WeilConjectures.Homological
end

end
