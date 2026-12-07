-- Prove2me | solution 1 for WeilConjectures.CurveTrace.Trace.closedShriekPush_exists
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T15:56:37.731684+00:00
-- url     : https://prove2.me/submissions/a0f122a3-2ba0-4752-8eaa-ed410d19aa53

import Mathlib
import Definitions.hex_ca.hex_5b.Def_WeilConjectures_CurveTrace_TraceClosedHeavy7
import Theorems.hex_0b.hex_90.Thm_WeilConjectures_CurveTrace_Trace_closedR1PhiLambda_coh
import Theorems.hex_54.hex_be.Thm_WeilConjectures_CurveTrace_Trace_closedShriek_frob_comm

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.CurveTrace.Trace.closedShriekPush_exists`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option Elab.async false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale CategoryTheory.Abelian

namespace WeilConjectures.CurveTrace.Trace

open CoefficientComplex CoefficientComplex.Coefficients CompactFrobenius FrameClass.DerivedLocal

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

section BaseChange

variable (n : ℕ)
  {Y Y' : Scheme.{0}}
  (g : Y' ⟶ Y)
  [IsFinite g]
  (σ : Y ⟶ Y)
  [IsIso σ]
  (σ' : Y' ⟶ Y')
  [IsIso σ']

end BaseChange

section ClosedR1Ab

variable {Xb Ub Zb Zh : Scheme.{0}}
  (ι : Ub ⟶ Xb)
  [IsOpenImmersion ι]
  (ib : Zb ⟶ Xb)
  [IsClosedImmersion ib]
  (ip : Zh ⟶ Ub)
  [IsClosedImmersion ip]
  (ιZ : Zh ⟶ Zb)
  [IsOpenImmersion ιZ]

variable (σ : Xb ⟶ Xb)
  (σZ : Zb ⟶ Zb)

variable {Z U : Scheme.{0}}
  (iZ : Z ⟶ U)

end ClosedR1Ab

section ClosedR1Lambda

variable (n : ℕ)

variable {Xb Ub Zb Zh Z U : Scheme.{0}}
  (ι : Ub ⟶ Xb)
  [IsOpenImmersion ι]
  (ib : Zb ⟶ Xb)
  [IsClosedImmersion ib]
  (ip : Zh ⟶ Ub)
  [IsClosedImmersion ip]
  (ιZ : Zh ⟶ Zb)
  [IsOpenImmersion ιZ]
  (iZ : Z ⟶ U)

variable (σ : Xb ⟶ Xb)
  [IsIso σ]
  (σZ : Zb ⟶ Zb)
  [IsIso σZ]

end ClosedR1Lambda

section Closed

variable (n : ℕ) {κ : Type} [Field κ] [Finite κ] (p : ℕ) [Fact p.Prime] [CharP κ p]
  {X U Z : Scheme.{0}} (c : X ⟶ Spec (.of κ)) (jX : U ⟶ X) [IsOpenImmersion jX]
  (iZ : Z ⟶ U) [IsClosedImmersion iZ]

attribute [local instance] WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.hasDerivedCategorySheaves
attribute [local instance] WeilConjectures.Etale.hasDerivedCategoryModuleCat

variable [IsProper c] [IsProper (iZ ≫ jX ≫ c)]

variable (P : CochainComplex (Sheaves Z n) ℤ) (m : ℤ) [P.IsStrictlyGE m]
  [CochainComplex.IsStrictlyGE (((CoefficientFibre.coefficientPushforward n iZ).mapHomologicalComplex
    (ComplexShape.up ℤ)).obj P) m]

theorem closedR1_H' :
    IsPullback (compactGeometricFrobenius p (iZ ≫ jX ≫ c) (𝟙 Z)).hom (closedLift c jX iZ)
      (closedLift c jX iZ) (compactGeometricFrobenius p c jX).hom :=
  IsPullback.of_horiz_isIso ⟨closedShriek_frob_comm p c jX iZ⟩

set_option maxHeartbeats 400000 in

theorem closedR1ΦΛc_coh (N : Sheaves Z n) :
    (coefficientPullback n (inv (tauSigma p c))).map (closedShriekΦΛc n c jX iZ N) ≫
        (bcΛ n (closedGeomMap c jX iZ) (inv (tauSigma p c)) (inv (tauSigma p (iZ ≫ jX ≫ c)))
          (closedGeomMap_sigma p c jX iZ)).app
          ((nativeShriek (closedHatIncl c jX iZ) n).obj ((coefficientPullback n (closedHatProj c jX iZ)).obj N)) ≫
        (CoefficientFibre.coefficientPushforward n (closedGeomMap c jX iZ)).map
          ((shriekPullBeta n p (iZ ≫ jX ≫ c) (𝟙 Z)).app N) =
      (shriekPullBeta n p c jX).app ((CoefficientFibre.coefficientPushforward n iZ).obj N) ≫
        closedShriekΦΛc n c jX iZ N := by
  rw [shriekPullBeta_app, shriekPullBeta_app]
  exact WeilConjectures.CurveTrace.Trace.closedR1PhiLambda_coh n (compactGeometricInclusion c jX) (closedGeomMap c jX iZ) (closedLift c jX iZ)
    (closedHatIncl c jX iZ) (closedShriek_S1 c jX iZ) iZ (compactGeometricProjection c jX)
    (closedHatProj c jX iZ) (closedLift_isPullback c jX iZ) (inv (tauSigma p c))
    (inv (tauSigma p (iZ ≫ jX ≫ c))) (closedGeomMap_sigma p c jX iZ)
    (compactGeometricFrobenius p c jX).hom (compactGeometricFrobenius p (iZ ≫ jX ≫ c) (𝟙 Z)).hom
    (compactGeometricFrobenius_cartesian p c jX)
    (compactGeometricFrobenius_cartesian p (iZ ≫ jX ≫ c) (𝟙 Z)) (closedR1_H' p c jX iZ)
    (compactGeometricFrobenius_projection p c jX)
    (compactGeometricFrobenius_projection p (iZ ≫ jX ≫ c) (𝟙 Z)) N

set_option maxHeartbeats 400000 in

/-- The compactly supported complex of a closed pushforward, with Frobenius -/
theorem _root_.solution :
    ∃ Φ : shriekPullPlus n c jX (((CoefficientFibre.coefficientPushforward n iZ).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj P) m ≅
        (CoefficientFibre.coefficientPushforward n (closedGeomMap c jX iZ)).mapCochainComplexPlus.obj
          (shriekPullPlus n (iZ ≫ jX ≫ c) (𝟙 Z) P m),
      (coefficientPullback n (inv (tauSigma p c))).mapCochainComplexPlus.map Φ.hom ≫
          closedBc n p c jX iZ (shriekPullPlus n (iZ ≫ jX ≫ c) (𝟙 Z) P m) ≫
          (CoefficientFibre.coefficientPushforward n (closedGeomMap c jX iZ)).mapCochainComplexPlus.map
            (closedBetaZ n p c jX iZ P m) =
        shriekPullBetaPlus n p c jX (((CoefficientFibre.coefficientPushforward n iZ).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj P) m ≫ Φ.hom := by
  refine ⟨closedShriekStrictIso n c jX iZ P m, ?_⟩
  apply ObjectProperty.hom_ext
  ext q : 1
  change (coefficientPullback n (inv (tauSigma p c))).map (closedShriekΦΛc n c jX iZ (P.X q)) ≫
      (bcΛ n (closedGeomMap c jX iZ) (inv (tauSigma p c)) (inv (tauSigma p (iZ ≫ jX ≫ c)))
        (closedGeomMap_sigma p c jX iZ)).app
        ((nativeShriek (closedHatIncl c jX iZ) n).obj
          ((coefficientPullback n (closedHatProj c jX iZ)).obj (P.X q))) ≫
      (CoefficientFibre.coefficientPushforward n (closedGeomMap c jX iZ)).map
        ((shriekPullBeta n p (iZ ≫ jX ≫ c) (𝟙 Z)).app (P.X q)) =
    (shriekPullBeta n p c jX).app ((CoefficientFibre.coefficientPushforward n iZ).obj (P.X q)) ≫
      closedShriekΦΛc n c jX iZ (P.X q)
  exact closedR1ΦΛc_coh n p c jX iZ (P.X q)

end Closed

end WeilConjectures.CurveTrace.Trace
end

end
