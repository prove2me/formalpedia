-- Prove2me | solution 1 for WeilConjectures.CurveTrace.Trace.closedShriek_frob_comm
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T05:50:17.067994+00:00
-- url     : https://prove2.me/submissions/7e994769-33c3-45ca-b661-2416917757e1

import Mathlib
import Definitions.hex_79.hex_9f.Def_WeilConjectures_CurveTrace_TraceClosed

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.CurveTrace.Trace.closedShriek_frob_comm`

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

/-- The geometric lift of the closed part commutes with Frobenius -/
theorem _root_.solution :
    (compactGeometricFrobenius p (iZ ≫ jX ≫ c) (𝟙 Z)).hom ≫ closedLift c jX iZ =
      closedLift c jX iZ ≫ (compactGeometricFrobenius p c jX).hom := by
  apply pullback.hom_ext
  · have h1 := closedLift_proj c jX iZ
    have h2 := compactGeometricFrobenius_projection p (iZ ≫ jX ≫ c) (𝟙 Z)
    have h3 := compactGeometricFrobenius_projection p c jX
    calc ((compactGeometricFrobenius p (iZ ≫ jX ≫ c) (𝟙 Z)).hom ≫ closedLift c jX iZ) ≫
          compactGeometricProjection c jX =
        (compactGeometricFrobenius p (iZ ≫ jX ≫ c) (𝟙 Z)).hom ≫
          (closedLift c jX iZ ≫ compactGeometricProjection c jX) := Category.assoc _ _ _
      _ = ((compactGeometricFrobenius p (iZ ≫ jX ≫ c) (𝟙 Z)).hom ≫ closedHatProj c jX iZ) ≫ iZ := by
          rw [h1, Category.assoc]
      _ = closedLift c jX iZ ≫ ((compactGeometricFrobenius p c jX).hom ≫
          compactGeometricProjection c jX) := by rw [h2, h3, h1]
      _ = _ := (Category.assoc _ _ _).symm
  · have h1 := closedLift_incl c jX iZ
    have h2 := compactGeometricFrobenius_square p (iZ ≫ jX ≫ c) (𝟙 Z)
    have h3 := compactGeometricFrobenius_square p c jX
    have h4 := closedGeomMap_sigma p c jX iZ
    calc ((compactGeometricFrobenius p (iZ ≫ jX ≫ c) (𝟙 Z)).hom ≫ closedLift c jX iZ) ≫
          compactGeometricInclusion c jX =
        (compactGeometricFrobenius p (iZ ≫ jX ≫ c) (𝟙 Z)).hom ≫
          (closedLift c jX iZ ≫ compactGeometricInclusion c jX) := Category.assoc _ _ _
      _ = ((compactGeometricFrobenius p (iZ ≫ jX ≫ c) (𝟙 Z)).hom ≫ closedHatIncl c jX iZ) ≫
          closedGeomMap c jX iZ := by rw [h1, Category.assoc]
      _ = closedHatIncl c jX iZ ≫ (inv (tauSigma p (iZ ≫ jX ≫ c)) ≫ closedGeomMap c jX iZ) := by
          rw [h2, Category.assoc]
      _ = (closedLift c jX iZ ≫ compactGeometricInclusion c jX) ≫ inv (tauSigma p c) := by
          rw [h4, h1, Category.assoc]
      _ = closedLift c jX iZ ≫ ((compactGeometricFrobenius p c jX).hom ≫
          compactGeometricInclusion c jX) := by rw [h3, Category.assoc]
      _ = _ := (Category.assoc _ _ _).symm

end Closed

end WeilConjectures.CurveTrace.Trace
end

end
