-- Prove2me | solution 1 for WeilConjectures.PoincareDuality.TraceFK.chartFractionMap_algebraMap
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T06:13:54.782529+00:00
-- url     : https://prove2.me/submissions/1fb1c43f-b844-4c26-b37d-6dcdf2a7d6a3

import Mathlib
import Definitions.hex_5f.hex_64.Def_WeilConjectures_PoincareDuality_TraceFKChartFractionSquare

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.PoincareDuality.TraceFK.chartFractionMap_algebraMap`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

namespace WeilConjectures.PoincareDuality.TraceFK

variable {X Y : Scheme.{0}} [IsIntegral X] [IsIntegral Y]
  (dX : ChartData X) (dY : ChartData Y)

attribute [local instance] WeilConjectures.Etale.ChartData.alg WeilConjectures.Curve.rightAlg

variable
  (a : Spec dX.B ⟶ Spec dY.B)
  (b : ((smallEtaleBaseChange (genericMap X)).obj dX.obj).left ⟶
    ((smallEtaleBaseChange (genericMap Y)).obj dY.obj).left)

set_option backward.isDefEq.respectTransparency.types false in

/-- The map of fraction fields extends the map of rings -/
theorem _root_.solution
    (h : b ≫ pullback.fst dY.obj.hom (genericMap Y) =
      pullback.fst dX.obj.hom (genericMap X) ≫ a) (x : dY.B) :
    chartFractionMap dX dY b (algebraMap dY.B dY.L x) =
      algebraMap dX.B dX.L ((Spec.preimage a) x) := by
  let pY := pullback.fst dY.obj.hom (genericMap Y)
  let pX := pullback.fst dX.obj.hom (genericMap X)
  let z := (Scheme.ΓSpecIso dY.B).inv x
  have hΓ : pY.appTop ≫ b.appTop = a.appTop ≫ pX.appTop :=
    (Scheme.Hom.comp_appTop b pY).symm.trans
      ((congrArg Scheme.Hom.appTop h).trans (Scheme.Hom.comp_appTop pX a))
  have ha : a.appTop z = (Scheme.ΓSpecIso dX.B).inv ((Spec.preimage a) x) := by
    rw [← Spec.map_preimage a, WeilConjectures.Etale.appTop_SpecMap_apply, Spec.preimage_map]
    exact congrArg (fun t ↦ (Scheme.ΓSpecIso dX.B).inv ((Spec.preimage a) t))
      (Iso.inv_hom_id_apply (Scheme.ΓSpecIso dY.B) x)
  calc
    _ = dX.ψ (b.appTop (pY.appTop z)) :=
      congrArg (fun t ↦ dX.ψ (b.appTop t)) (dY.ψinv_algebraMap x)
    _ = dX.ψ (pX.appTop (a.appTop z)) :=
      congrArg dX.ψ (ConcreteCategory.congr_hom hΓ z)
    _ = _ := (congrArg (fun t ↦ dX.ψ (pX.appTop t)) ha).trans (dX.ψ_fst _)

end WeilConjectures.PoincareDuality.TraceFK
end

end
