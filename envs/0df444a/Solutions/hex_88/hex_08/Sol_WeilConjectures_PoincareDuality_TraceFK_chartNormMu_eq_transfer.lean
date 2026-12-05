-- Prove2me | solution 1 for WeilConjectures.PoincareDuality.TraceFK.chartNormMu_eq_transfer
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T15:39:24.362684+00:00
-- url     : https://prove2.me/submissions/fe8f2443-c544-423a-b7ed-3850bace2fcb

import Mathlib
import Definitions.hex_01.hex_32.Def_WeilConjectures_Etale_TraceFlatDegreeZeroHeavy2
import Theorems.hex_47.hex_8e.Thm_WeilConjectures_PoincareDuality_TraceFK_chartMuPointEval_injective
import Theorems.hex_8f.hex_f6.Thm_WeilConjectures_PoincareDuality_TraceFK_chartMu_weightedValue
import Theorems.hex_b6.hex_6f.Thm_WeilConjectures_PoincareDuality_TraceFK_chartNormMu_affineValue

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.PoincareDuality.TraceFK.chartNormMu_eq_transfer`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.Etale WeilConjectures.Etale.TraceFlat
open WeilConjectures.TraceFormula.Finiteness (germ)

namespace WeilConjectures.PoincareDuality.TraceFK

private theorem chartUnitValue_injective {K : Type} [Field K] :
    Function.Injective (chartUnitValue (K := K)) := by
  intro a b h
  apply ULift.ext
  exact Additive.toMul.injective (Units.ext h)

set_option backward.isDefEq.respectTransparency.types false in
private theorem chartMuAffine_isTrace {k : Type} [Field k] {X Y : Scheme.{0}}
    (f : X ⟶ Y) [IsFinite f] [Flat f] [IsLocallyNoetherian Y]
    (c : Y ⟶ Spec (.of k)) (n : ℕ) [NeZero n] {ζ : k} (hζ : IsPrimitiveRoot ζ n)
    (V : Y.AffineEtale) :
    let U := (Scheme.AffineEtale.Spec Y).obj V
    let H := (smallEtalePushforward f).obj ((smallEtalePullback f).obj (mu Y n))
    ∀ z : ToType (H.obj.obj (op U)),
      IsTraceSection f (mu Y n) z
        (((smallEtalePushforward f).map (flat f (betaMu f n)) ≫ chartNormMu f n).hom.app (op U) z) := by
  intro U H z K _ _ s x
  let pt := Scheme.pointSmallEtale s
  let v := (smallEtalePushforward f).map (flat f (betaMu f n))
  let z' := v.hom.app (op U) z
  apply chartMuPointEval_injective s c hζ
  apply chartUnitValue_injective
  have hv := pt.toPresheafFiber_naturality_apply v.hom U x z
  change chartUnitValue (chartMuPointEval s n
      (pt.toPresheafFiber U x (mu Y n).obj ((chartNormMu f n).hom.app (op U) z'))) =
    chartUnitValue (chartMuPointEval s n
      (weightedStalkTrace f s (mu Y n) (fibreWeight f s) (germ H x z)))
  refine (chartNormMu_affineValue f s n V x z').trans ?_
  refine (Finset.prod_congr rfl (fun t _ ↦ ?_)).trans
    (chartMu_weightedValue f s n (germ H x z)).symm
  exact congrArg (fun u ↦ chartUnitValue (chartMuPointEval t.val n
    (stalkMap f s (mu X n) t u)) ^ fibreWeight f s t) hv.symm

set_option backward.isDefEq.respectTransparency.types false in

/-- The norm on μ_n is the transfer -/
theorem _root_.solution {k : Type} [Field k] {X Y : Scheme.{0}}
    (f : X ⟶ Y) [IsFinite f] [Flat f] [LocallyOfFinitePresentation f] [IsLocallyNoetherian Y]
    (c : Y ⟶ Spec (.of k)) (n : ℕ) [NeZero n] {ζ : k} (hζ : IsPrimitiveRoot ζ n) :
    (smallEtalePushforward f).map (flat f (betaMu f n)) ≫ chartNormMu f n =
      (finiteFlatTrace f).hom.app (mu Y n) := by
  let T := (finiteFlatTrace f).hom.app (mu Y n)
  let N := (smallEtalePushforward f).map (flat f (betaMu f n)) ≫ chartNormMu f n
  apply Sheaf.hom_ext
  apply (Functor.IsCoverDense.restrictHomEquivHom
    (G := Scheme.AffineEtale.Spec Y) (ℱ' := mu Y n)).symm.injective
  apply NatTrans.ext
  funext V
  apply AddCommGrpCat.hom_ext
  apply AddMonoidHom.ext
  intro z
  change N.hom.app (op ((Scheme.AffineEtale.Spec Y).obj V.unop)) z =
    T.hom.app (op ((Scheme.AffineEtale.Spec Y).obj V.unop)) z
  apply IsTraceSection.unique f (mu Y n) (chartMuAffine_isTrace f c n hζ V.unop z)
  intro K _ _ s x
  have hT := traceOfLocal_stalk f (mu Y n) (locallyRealizesTrace_finiteFlat f (mu Y n)) s
  change (Scheme.pointSmallEtale s).sheafFiber.map T = _ at hT
  exact (((Scheme.pointSmallEtale s).toPresheafFiber_naturality_apply T.hom _ x z).symm).trans
    (ConcreteCategory.congr_hom hT
      (germ ((smallEtalePushforward f).obj ((smallEtalePullback f).obj (mu Y n))) x z))

end WeilConjectures.PoincareDuality.TraceFK
end

end
