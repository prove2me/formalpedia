-- Prove2me | solution 1 for WeilConjectures.Homological.exactPlusHomologyNatIso_shift
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T22:53:35.567929+00:00
-- url     : https://prove2.me/submissions/24698821-3f8c-47df-992d-6360a9755050

import Mathlib
import Theorems.hex_b1.hex_8d.Thm_WeilConjectures_Homological_derivedHomologyNatIso_shift
import Theorems.hex_c5.hex_85.Thm_WeilConjectures_Homological_exactPlusHomologyNatIso_hom_app
import Theorems.hex_c3.hex_b2.Thm_WeilConjectures_Homological_plus_shiftIso_hom_app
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
# Solution of `WeilConjectures.Homological.exactPlusHomologyNatIso_shift`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory CategoryTheory.Limits

open WeilConjectures.TraceFormula.Additivity (pullPlus pullPlusιIso)
open WeilConjectures.PoincareDuality.TraceFK (exactPlusHomologyNatIso)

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

end Derived

section Plus

variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
  [HasDerivedCategory A] [HasDerivedCategory B]

local notation "dHN" => WeilConjectures.PoincareDuality.TraceFK.derivedHomologyNatIso

/-- $H^a\varphi^+\cong\varphi H^a$ commutes with shifts -/
theorem _root_.solution (φ : A ⥤ B) [φ.Additive] [PreservesFiniteLimits φ]
    [PreservesFiniteColimits φ] (n a a' : ℤ) (h : n + a = a') (Y : DerivedCategory.Plus A) :
    (DerivedCategory.Plus.homologyFunctor B a).map (((pullPlus φ).commShiftIso n).hom.app Y) ≫
      ((DerivedCategory.Plus.homologyFunctor B 0).shiftIso n a a' h).hom.app ((pullPlus φ).obj Y) ≫
      (exactPlusHomologyNatIso φ a').hom.app Y =
    (exactPlusHomologyNatIso φ a).hom.app (Y⟦n⟧) ≫
      φ.map (((DerivedCategory.Plus.homologyFunctor A 0).shiftIso n a a' h).hom.app Y) := by
  rw [exactPlusHomologyNatIso_hom_app, exactPlusHomologyNatIso_hom_app, plus_shiftIso_hom_app,
    plus_shiftIso_hom_app]
  have e := NatTrans.shift_app_comm (pullPlusιIso φ).hom n Y
  simp only [Functor.commShiftIso_comp_hom_app, ObjectProperty.liftCompιIso, Iso.refl_hom,
    NatTrans.id_app] at e
  erw [CategoryTheory.Functor.map_id, Category.comp_id, Category.id_comp] at e
  have hd := derivedHomologyNatIso_shift φ n a a' h (DerivedCategory.Plus.ι.obj Y)
  have hn := (dHN φ a).hom.naturality ((DerivedCategory.Plus.ι.commShiftIso n).hom.app Y)
  simp only [Functor.comp_map] at hn
  change (DerivedCategory.homologyFunctor B a).map
    (DerivedCategory.Plus.ι.map (((pullPlus φ).commShiftIso n).hom.app Y)) ≫ _ = _
  simp only [Category.assoc]
  rw [← Functor.map_comp_assoc]
  erw [e]
  rw [Functor.map_comp, Category.assoc]
  erw [hd, reassoc_of% hn]
  rw [Functor.map_comp]

end Plus

end WeilConjectures.Homological
end

end
