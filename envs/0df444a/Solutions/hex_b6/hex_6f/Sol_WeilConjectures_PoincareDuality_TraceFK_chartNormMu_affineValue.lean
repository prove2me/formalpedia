-- Prove2me | solution 1 for WeilConjectures.PoincareDuality.TraceFK.chartNormMu_affineValue
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T15:10:26.109004+00:00
-- url     : https://prove2.me/submissions/4c9064da-30b7-4a75-b5b7-1a527ace3d65

import Mathlib
import Definitions.hex_4e.hex_cc.Def_WeilConjectures_PoincareDuality_TraceFKChartNormMuWeighted
import Theorems.hex_0c.hex_5e.Thm_WeilConjectures_PoincareDuality_TraceFK_chartNormMu_app_affine_unit
import Theorems.hex_d6.hex_eb.Thm_WeilConjectures_PoincareDuality_TraceFK_chartNormOver_pointValues

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.PoincareDuality.TraceFK.chartNormMu_affineValue`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.Etale

namespace WeilConjectures.PoincareDuality.TraceFK

variable {k K : Type} [Field k] [Field K] [IsSepClosed K] {Y : Scheme.{0}}
  (s : Spec (.of K) ⟶ Y)

set_option backward.isDefEq.respectTransparency.types false in
@[reassoc]
theorem chartMuPointEval_germ (n : ℕ) (V : Y.Etale)
    (x : (Scheme.pointSmallEtale s).fiber.obj V) :
    (Scheme.pointSmallEtale s).toPresheafFiber V x (mu Y n).obj ≫ chartMuPointEval s n =
      (kernel.ι (n • 𝟙 (Gm Y))).hom.app (op V) ≫ chartGmPointApp s V x := by
  let pt := Scheme.pointSmallEtale s
  let i := kernel.ι (n • 𝟙 (Gm Y))
  change pt.toPresheafFiber V x (mu Y n).obj ≫
      pt.presheafFiber.map i.hom ≫ chartGmPointEval s = _
  rw [← Category.assoc, pt.toPresheafFiber_naturality, Category.assoc, chartGmPointEval_germ]

end WeilConjectures.PoincareDuality.TraceFK
end

end

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.Etale WeilConjectures.Etale.TraceFlat

namespace WeilConjectures.PoincareDuality.TraceFK

set_option backward.isDefEq.respectTransparency.types false in
/-- Values of the norm on μ_n at a point -/
theorem _root_.solution {X Y : Scheme.{0}} (f : X ⟶ Y)
    [IsFinite f] [Flat f] [IsLocallyNoetherian Y] {K : Type} [Field K] [IsAlgClosed K]
    (s : Spec (.of K) ⟶ Y) (n : ℕ) (V : Y.AffineEtale) :
    let U := (Scheme.AffineEtale.Spec Y).obj V
    let U' := (smallEtaleBaseChange f).obj U
    let : Finite (FibPt f s) := fibPt_finite
    let : Fintype (FibPt f s) := Fintype.ofFinite _
    ∀ (x : (Scheme.pointSmallEtale s).fiber.obj U) (z : ToType ((mu X n).obj.obj (op U'))),
      chartUnitValue (chartMuPointEval s n
        ((Scheme.pointSmallEtale s).toPresheafFiber U x (mu Y n).obj
          ((chartNormMu f n).hom.app (op U) z))) =
      ∏ t : FibPt f s, chartUnitValue (chartMuPointEval t.val n
        (stalkMap f s (mu X n) t ((Scheme.pointSmallEtale s).toPresheafFiber U x
          ((smallEtalePushforward f).obj (mu X n)).obj z))) ^ fibreWeight f s t := by
  intro U U' _ _ x z
  have : IsAffine U.left := inferInstanceAs (IsAffine (Spec _))
  let pt := Scheme.pointSmallEtale s
  let ιX := kernel.ι (n • 𝟙 (Gm X))
  let ιY := kernel.ι (n • 𝟙 (Gm Y))
  let a := (Gm.unit X (ιX.hom.app (op U') z)).val
  have hY := ConcreteCategory.congr_hom (chartMuPointEval_germ s n U x)
    ((chartNormMu f n).hom.app (op U) z)
  change chartMuPointEval s n (pt.toPresheafFiber U x (mu Y n).obj
      ((chartNormMu f n).hom.app (op U) z)) =
    chartGmPointApp s U x (ιY.hom.app (op U) ((chartNormMu f n).hom.app (op U) z)) at hY
  rw [hY]
  change chartPointRingEval x.left
      (Gm.unit Y (ιY.hom.app (op U) ((chartNormMu f n).hom.app (op U) z))).val = _
  have hnorm := chartNormMu_app_affine_unit f n V z
  rw [hnorm]
  refine (chartNormOver_pointValues f s U x a).trans (Finset.prod_congr rfl (fun t _ ↦ ?_))
  congr 1
  let x' := liftPt f s t x
  have hg := toPresheafFiber_stalkMap_apply f s (mu X n) t U x z
  have hX := ConcreteCategory.congr_hom (chartMuPointEval_germ t.val n U' x') z
  change chartMuPointEval t.val n
      ((Scheme.pointSmallEtale t.val).toPresheafFiber U' x' (mu X n).obj z) =
    chartGmPointApp t.val U' x' (ιX.hom.app (op U') z) at hX
  have hZ := (congrArg (fun v ↦ chartMuPointEval t.val n v) hg).trans hX
  exact (congrArg chartUnitValue hZ).symm

end WeilConjectures.PoincareDuality.TraceFK
end

end
