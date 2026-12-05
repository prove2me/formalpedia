-- Prove2me | solution 1 for WeilConjectures.PoincareDuality.TraceFK.qfTraceConst_openFiniteModel_baseChange
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-04T00:29:16.75048+00:00
-- url     : https://prove2.me/submissions/7bc82eb1-4681-4724-a565-639e1cd306c9

import Mathlib
import Theorems.hex_03.hex_4d.Thm_WeilConjectures_PoincareDuality_TraceFK_qfConst_baseChange_normalized
import Theorems.hex_07.hex_66.Thm_WeilConjectures_PoincareDuality_TraceFK_qfConst_nativeApp_precomp_two
import Theorems.hex_b5.hex_13.Thm_WeilConjectures_PoincareDuality_TraceFK_qfConst_nativeApp_pullback_const

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.PoincareDuality.TraceFK.qfTraceConst_openFiniteModel_baseChange`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.CurveTrace.ParallelComponents.Pasting (shriekCartesianIso)
namespace WeilConjectures.PoincareDuality.TraceFK
local notation "PB" => smallEtalePullback

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false in
/-- The quasi-finite trace on constants commutes with base change -/
theorem _root_.solution {U P Y U' P' Y' : Scheme.{0}}
    (j : U ⟶ P) (p : P ⟶ Y) (j' : U' ⟶ P') (p' : P' ⟶ Y')
    [IsOpenImmersion j] [IsOpenImmersion j'] [IsFinite p] [IsFinite p']
    {i : P' ⟶ P} {u : U' ⟶ U} {v : Y' ⟶ Y}
    (hJ : IsPullback u j' j i) (hP : IsPullback i p' p v)
    [Flat (j ≫ p)] [LocallyOfFinitePresentation (j ≫ p)]
    [Flat (j' ≫ p')] [LocallyOfFinitePresentation (j' ≫ p')] (A : Ab.{1}) :
    (PB v).map ((qfTraceConst (openFiniteModel j p)).app A) ≫ (constIso v A).hom =
      higherDirectImageBaseChange hP 0 ((shriek j).obj (const U A)) ≫
        (higherDirectImage p' 0).map
          ((shriekCartesianIso j i u j' hJ).hom.app (const U A) ≫
            (shriek j').map (constIso u A).hom) ≫
        (qfTraceConst (openFiniteModel j' p')).app A := by
  have hL := qfConst_nativeApp_pullback_const j p v A
  have hR := qfConst_nativeApp_precomp_two j' p' A
    (higherDirectImageBaseChange hP 0 ((shriek j).obj (const U A)))
    ((higherDirectImage p' 0).map
      ((shriekCartesianIso j i u j' hJ).hom.app (const U A) ≫
        (shriek j').map (constIso u A).hom))
  exact hL.trans ((qfConst_baseChange_normalized j p j' p' hJ hP A).trans hR.symm)

end WeilConjectures.PoincareDuality.TraceFK
end

end
