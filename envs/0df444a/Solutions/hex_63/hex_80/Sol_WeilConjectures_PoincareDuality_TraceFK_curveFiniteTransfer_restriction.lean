-- Prove2me | solution 1 for WeilConjectures.PoincareDuality.TraceFK.curveFiniteTransfer_restriction
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-04T01:06:15.092693+00:00
-- url     : https://prove2.me/submissions/c712d1ed-0e60-401d-90a5-39afe517c23b

import Mathlib
import Theorems.hex_fa.hex_b7.Thm_WeilConjectures_PoincareDuality_TraceFK_curveFiniteSource_restriction
import Theorems.hex_6f.hex_ff.Thm_WeilConjectures_PoincareDuality_TraceFK_curve_openFiniteConstTrace_baseChange

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.PoincareDuality.TraceFK.curveFiniteTransfer_restriction`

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

include hP in

/-- Restriction of the finite trace with supports along a cartesian square -/
theorem _root_.solution
    (z : ((shriek j).obj (const U B)).H 2) :
    let C := (shriek j).obj (const U B)
    let C' := (shriek j').obj (const U' B)
    let e : (smallEtalePullback i).obj C ⟶ C' :=
      (shriekCartesianIso j i u j' hJ).hom.app (const U B) ≫
        (shriek j').map (constIso u B).hom
    pullbackCoeff v (betaConst v B) 2
      (Sheaf.H.map (openFiniteConstTrace j p B) 2 ((HFiniteEquiv p C 2).symm z)) =
    Sheaf.H.map (openFiniteConstTrace j' p' B) 2
      ((HFiniteEquiv p' C' 2).symm
        (Sheaf.H.map e 2
          (pullbackCoeff i ((smallEtalePullbackPushforwardAdjunction i).unit.app C) 2 z))) := by
  intro C C' e
  let adj := smallEtalePullbackPushforwardAdjunction v
  let b := (bcMap hP).app C
  let a := (smallEtalePushforward p').map e
  let T := openFiniteConstTrace j p B
  let T' := openFiniteConstTrace j' p' B
  let y := (HFiniteEquiv p C 2).symm z
  let β₀ := adj.homEquiv _ _ b
  let β := adj.homEquiv _ _ (b ≫ a)
  have hcoefficient : T ≫ betaConst v B = β ≫ (smallEtalePushforward v).map T' := by
    exact adj.homEquiv_naturality_left_square T (constIso v B).hom (b ≫ a) T'
      (by simpa only [Category.assoc] using
        curve_openFiniteConstTrace_baseChange j p j' p' hJ hP B)
  have hn := pullbackCoeff_naturality v T T' β (betaConst v B) hcoefficient 2 y
  have hp : (𝟙 _) ≫ β = β₀ ≫ (smallEtalePushforward v).map a := by
    rw [Category.id_comp]
    exact adj.homEquiv_naturality_right b a
  have hpost := pullbackCoeff_naturality v (𝟙 _) a β₀ β hp 2 y
  rw [Sheaf.H.map_id_apply] at hpost
  rw [hpost] at hn
  have hs := curveFiniteSource_restriction j p j' p' hJ hP B z
  exact hn.trans (congrArg (Sheaf.H.map T' 2) hs)

end
end WeilConjectures.PoincareDuality.TraceFK
end

end
