-- Prove2me | solution 1 for WeilConjectures.Homological.singleHomology_shift
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T04:30:29.552327+00:00
-- url     : https://prove2.me/submissions/a5c61173-69a3-43cc-93e5-ac81088e1f11

import Mathlib
import Definitions.hex_5d.hex_d7.Def_WeilConjectures_PoincareDuality_TraceFKTopEdgeReadbackNat
import Theorems.hex_77.hex_a0.Thm_WeilConjectures_Homological_plusSingle_shiftIso_hom_app
import Theorems.hex_c3.hex_b2.Thm_WeilConjectures_Homological_plus_shiftIso_hom_app
import Theorems.hex_ae.hex_b5.Thm_WeilConjectures_Homological_singleFunctorCompHomologyFunctorIso_shift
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
# Solution of `WeilConjectures.Homological.singleHomology_shift`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits HomologicalComplex

open private WeilConjectures.PoincareDuality.TraceFK.singleHomology from Definitions.hex_5d.hex_d7.Def_WeilConjectures_PoincareDuality_TraceFKTopEdgeReadbackNat

local notation "sH" => WeilConjectures.PoincareDuality.TraceFK.singleHomology

namespace WeilConjectures.Homological

variable {C : Type*} [Category* C] [Abelian C]

/-- The identification $H^nS_n\cong\mathrm{id}$ commutes with shifts in $D^+$ -/
theorem _root_.solution {A : Type*} [Category* A] [Abelian A] [HasDerivedCategory A] (n : ℤ) (W : A) :
    (DerivedCategory.Plus.homologyFunctor A n).map
        (((DerivedCategory.Plus.singleFunctors A).shiftIso 1 n (n + 1) (by omega)).hom.app W) ≫
      (sH n : _ ≅ 𝟭 A).hom.app W =
    ((DerivedCategory.Plus.homologyFunctor A 0).shiftIso 1 n (n + 1) (by omega)).hom.app
        ((DerivedCategory.Plus.singleFunctor A (n + 1)).obj W) ≫
      (sH (n + 1) : _ ≅ 𝟭 A).hom.app W := by
  have hP := plusSingle_shiftIso_hom_app (A := A) 1 n (n + 1) (by omega) W
  have hS := plus_shiftIso_hom_app (A := A) 1 n (n + 1) (by omega)
    ((DerivedCategory.Plus.singleFunctor A (n + 1)).obj W)
  have hsH : ∀ k : ℤ, (sH k : _ ≅ 𝟭 A).hom.app W =
      (DerivedCategory.singleFunctorCompHomologyFunctorIso A k).hom.app W := by
    intro k
    simp [WeilConjectures.PoincareDuality.TraceFK.singleHomology, DerivedCategory.Plus.singleFunctorιIso]
    exact Category.id_comp _
  rw [hsH, hsH, hS]
  change (DerivedCategory.homologyFunctor A n).map (DerivedCategory.Plus.ι.map
      (((DerivedCategory.Plus.singleFunctors A).shiftIso 1 n (n + 1) (by omega)).hom.app W)) ≫ _ = _
  rw [hP, Functor.map_comp, Category.assoc, singleFunctorCompHomologyFunctorIso_shift, Category.assoc]
  rfl

end WeilConjectures.Homological
end

end
