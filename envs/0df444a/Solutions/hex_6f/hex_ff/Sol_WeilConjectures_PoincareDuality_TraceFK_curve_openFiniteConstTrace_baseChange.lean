-- Prove2me | solution 1 for WeilConjectures.PoincareDuality.TraceFK.curve_openFiniteConstTrace_baseChange
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-04T00:43:48.077138+00:00
-- url     : https://prove2.me/submissions/84d8e5f4-42eb-4013-ab79-5a273799be22

import Mathlib
import Theorems.hex_69.hex_2e.Thm_WeilConjectures_TraceFormula_Proj_higherDirectImageBaseChange_zero
import Theorems.hex_b5.hex_31.Thm_WeilConjectures_PoincareDuality_TraceFK_qfTraceConst_openFiniteModel_baseChange
import Theorems.hex_f6.hex_ca.Thm_WeilConjectures_PoincareDuality_TraceFK_qfTraceConst_openFiniteModel_zero

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.PoincareDuality.TraceFK.curve_openFiniteConstTrace_baseChange`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.CurveTrace.ParallelComponents.Pasting (shriekCartesianIso)
namespace WeilConjectures.PoincareDuality.TraceFK

section
variable {U P Y U' P' Y' : Scheme.{0}}
  (j : U ⟶ P) (p : P ⟶ Y) (j' : U' ⟶ P') (p' : P' ⟶ Y')
  [IsOpenImmersion j] [IsOpenImmersion j'] [IsFinite p] [IsFinite p']
  {i : P' ⟶ P} {u : U' ⟶ U} {v : Y' ⟶ Y}
  (hJ : IsPullback u j' j i) (hP : IsPullback i p' p v)
  [Flat (j ≫ p)] [LocallyOfFinitePresentation (j ≫ p)]
  [Flat (j' ≫ p')] [LocallyOfFinitePresentation (j' ≫ p')]
  (B : Ab.{1})

/-- The finite trace with supports commutes with base change -/
theorem _root_.solution :
    let C := (shriek j).obj (const U B)
    let C' := (shriek j').obj (const U' B)
    let e : (smallEtalePullback i).obj C ⟶ C' :=
      (shriekCartesianIso j i u j' hJ).hom.app (const U B) ≫
        (shriek j').map (constIso u B).hom
    (smallEtalePullback v).map (openFiniteConstTrace j p B) ≫ (constIso v B).hom =
      (bcMap hP).app C ≫ (smallEtalePushforward p').map e ≫
        openFiniteConstTrace j' p' B := by
  intro C C' e
  let Z := (higherDirectImageZeroIso p).hom.app C
  let Z' := (higherDirectImageZeroIso p').hom
  let a := (smallEtalePullback v).map Z
  let b := higherDirectImageBaseChange hP 0 C
  let c := (bcMap hP).app C
  let H := higherDirectImage p' 0
  let Pfibre := smallEtalePushforward p'
  let T := openFiniteConstTrace j p B
  let T' := openFiniteConstTrace j' p' B
  have hL : (qfTraceConst (openFiniteModel j p)).app B = Z ≫ T :=
    qfTraceConst_openFiniteModel_zero j p B
  have hR : (qfTraceConst (openFiniteModel j' p')).app B = Z'.app C' ≫ T' :=
    qfTraceConst_openFiniteModel_zero j' p' B
  have hz : b ≫ Z'.app ((smallEtalePullback i).obj C) = a ≫ c :=
    TraceFormula.Proj.higherDirectImageBaseChange_zero hP
  have hn : H.map e ≫ Z'.app C' =
      Z'.app ((smallEtalePullback i).obj C) ≫ Pfibre.map e := Z'.naturality e
  have ht : a ≫ ((smallEtalePullback v).map T ≫ (constIso v B).hom) =
      a ≫ (c ≫ Pfibre.map e ≫ T') := by
    calc
      _ = (smallEtalePullback v).map ((qfTraceConst (openFiniteModel j p)).app B) ≫
          (constIso v B).hom := by
        rw [hL, Functor.map_comp, Category.assoc]
      _ = b ≫ H.map e ≫ (qfTraceConst (openFiniteModel j' p')).app B :=
        qfTraceConst_openFiniteModel_baseChange j p j' p' hJ hP B
      _ = b ≫ H.map e ≫ Z'.app C' ≫ T' := by rw [hR]
      _ = b ≫ Z'.app ((smallEtalePullback i).obj C) ≫ Pfibre.map e ≫ T' := by
        rw [reassoc_of% hn]
      _ = a ≫ (c ≫ Pfibre.map e ≫ T') := by rw [reassoc_of% hz]
  exact (cancel_epi a).mp ht

end
end WeilConjectures.PoincareDuality.TraceFK
end

end
