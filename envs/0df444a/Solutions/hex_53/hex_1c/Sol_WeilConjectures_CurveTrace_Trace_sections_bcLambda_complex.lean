-- Prove2me | solution 1 for WeilConjectures.CurveTrace.Trace.sections_bcLambda_complex
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-04T02:58:25.700182+00:00
-- url     : https://prove2.me/submissions/d7a8951c-43f3-4afb-b523-ef1e1356d1ed

import Mathlib
import Theorems.hex_b4.hex_20.Thm_WeilConjectures_CurveTrace_Trace_sections_bcLambda

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.CurveTrace.Trace.sections_bcLambda_complex`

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

variable (n : ℕ) {Y Y' : Scheme.{0}} (g : Y' ⟶ Y) [IsFinite g] (σ : Y ⟶ Y) [IsIso σ]
  (σ' : Y' ⟶ Y') [IsIso σ'] (hσ : σ' ≫ g = g ≫ σ)

/-- Global sections of the finite base change map, read degreewise on a complex -/
theorem _root_.solution (K : CochainComplex.Plus (Sheaves Y' n))
    (φ : (coefficientPullback n σ').mapCochainComplexPlus.obj K ⟶ K) (q : ℤ) :
    (nativeSectionsPullbackIso n σ).hom.app
        (((CoefficientFibre.coefficientPushforward n g).mapCochainComplexPlus.obj K).obj.X q) ≫
      (nativeSections Y n).map (𝟙 (((coefficientPullback n σ).mapCochainComplexPlus.obj
        ((CoefficientFibre.coefficientPushforward n g).mapCochainComplexPlus.obj K)).obj.X q)) ≫
      (nativeSections Y n).map ((bcΛ n g σ σ' hσ).app (K.obj.X q)) ≫
      (nativeSections Y n).map
        (((CoefficientFibre.coefficientPushforward n g).mapCochainComplexPlus.map φ).hom.f q) ≫
      (pushSectionsIso n g).hom.app (K.obj.X q) =
    (pushSectionsIso n g).hom.app (K.obj.X q) ≫
      (nativeSectionsPullbackIso n σ').hom.app (K.obj.X q) ≫
      (nativeSections Y' n).map (𝟙 (((coefficientPullback n σ').mapCochainComplexPlus.obj K).obj.X q)) ≫
      (nativeSections Y' n).map (φ.hom.f q) := by
  erw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.id_comp, Category.id_comp]
  have h := WeilConjectures.CurveTrace.Trace.sections_bcLambda n g σ σ' hσ (K.obj.X q) (K.obj.X q) (φ.hom.f q)
  simp only [CategoryTheory.Functor.map_comp, Category.assoc] at h
  exact h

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
  (hσ : σZ ≫ ib = ib ≫ σ)

end ClosedR1Lambda

section Closed

variable (n : ℕ) {κ : Type} [Field κ] [Finite κ] (p : ℕ) [Fact p.Prime] [CharP κ p]
  {X U Z : Scheme.{0}} (c : X ⟶ Spec (.of κ)) (jX : U ⟶ X) [IsOpenImmersion jX]
  (iZ : Z ⟶ U) [IsClosedImmersion iZ]

variable [IsProper c] [IsProper (iZ ≫ jX ≫ c)]

variable (P : CochainComplex (Sheaves Z n) ℤ) (m : ℤ) [P.IsStrictlyGE m]
  [CochainComplex.IsStrictlyGE (((CoefficientFibre.coefficientPushforward n iZ).mapHomologicalComplex
    (ComplexShape.up ℤ)).obj P) m]

end Closed

end WeilConjectures.CurveTrace.Trace
end

end
