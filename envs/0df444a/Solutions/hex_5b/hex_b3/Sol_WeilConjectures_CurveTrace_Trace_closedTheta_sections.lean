-- Prove2me | solution 1 for WeilConjectures.CurveTrace.Trace.closedTheta_sections
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-04T03:16:57.040878+00:00
-- url     : https://prove2.me/submissions/3d9a15c3-45be-4fc3-9ce7-9054e23d08ef

import Mathlib
import Theorems.hex_e5.hex_75.Thm_WeilConjectures_CurveTrace_Trace_closedTheta_sections_abs

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.CurveTrace.Trace.closedTheta_sections`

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

set_option maxHeartbeats 400000 in

/-- Global sections of the Frobenius of the closed part -/
theorem _root_.solution :
    strictPullbackMap (nativeSections (geom c) n) (coefficientPullback n (inv (tauSigma p c)))
        (nativeSections (geom c) n) (nativeSectionsPullbackIso n (inv (tauSigma p c))).hom
        (closedPushedTotal n c jX iZ P m) _ _ (Iso.refl _) (closedTheta n p c jX iZ P m) ≫
        (pushedSectionsPlusIso n (closedGeomMap c jX iZ)
          (totalResolutionPlus n (iZ ≫ jX ≫ c) (𝟙 Z) P m)).hom =
      (pushedSectionsPlusIso n (closedGeomMap c jX iZ)
          (totalResolutionPlus n (iZ ≫ jX ≫ c) (𝟙 Z) P m)).hom ≫
        totalStrictMap n p (iZ ≫ jX ≫ c) (𝟙 Z) P m (totalPullNative n p (iZ ≫ jX ≫ c) (𝟙 Z) P m) := by
  exact WeilConjectures.CurveTrace.Trace.closedTheta_sections_abs n (closedGeomMap c jX iZ) _ _ (closedGeomMap_sigma p c jX iZ) _ _

end Closed

end WeilConjectures.CurveTrace.Trace
end

end
