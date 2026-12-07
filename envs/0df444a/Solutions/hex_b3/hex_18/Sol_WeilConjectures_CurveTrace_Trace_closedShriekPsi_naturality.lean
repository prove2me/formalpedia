-- Prove2me | solution 1 for WeilConjectures.CurveTrace.Trace.closedShriekPsi_naturality
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T05:50:14.831968+00:00
-- url     : https://prove2.me/submissions/366cf7e6-8c99-4c00-b4f5-8a62e422eb52

import Mathlib
import Definitions.hex_79.hex_9f.Def_WeilConjectures_CurveTrace_TraceClosed

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.CurveTrace.Trace.closedShriekPsi_naturality`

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

variable {Xb Ub Zb Zh : Scheme.{0}} (ι : Ub ⟶ Xb) [IsOpenImmersion ι] (ib : Zb ⟶ Xb)
  [IsClosedImmersion ib] (ip : Zh ⟶ Ub) [IsClosedImmersion ip] (ιZ : Zh ⟶ Zb)
  [IsOpenImmersion ιZ] (S1 : IsPullback ip ιZ ι ib)

/-- Naturality of the adjoint closed comparison -/
theorem _root_.solution {M M' : SmallEtaleAbelianSheaf Zh} (x : M ⟶ M') :
    (shriek ι).map ((smallEtalePushforward ip).map x) ≫ closedShriekPsi ι ib ip ιZ S1 M' =
      closedShriekPsi ι ib ip ιZ S1 M ≫ (smallEtalePushforward ib).map ((shriek ιZ).map x) := by
  apply ((smallEtalePullbackPushforwardAdjunction ib).homEquiv _ _).symm.injective
  simp only [Adjunction.homEquiv_counit, CategoryTheory.Functor.map_comp, Category.assoc]
  rw [closedShriekPsi_transpose, Adjunction.counit_naturality,
    reassoc_of% (closedShriekPsi_transpose ι ib ip ιZ S1 M)]
  have n1 := (ParallelComponents.Pasting.shriekCartesianIso ι ib ip ιZ S1).hom.naturality
    ((smallEtalePushforward ip).map x)
  have n2 := (smallEtalePullbackPushforwardAdjunction ip).counit.naturality x
  simp only [Functor.comp_map, Functor.id_map, Functor.comp_obj, Functor.id_obj] at n1 n2
  simp only [closedShriekTau, Category.assoc]
  rw [reassoc_of% n1]
  simp only [← CategoryTheory.Functor.map_comp, n2]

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
  (S1 : IsPullback ip ιZ ι ib)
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

variable [IsProper c] [IsProper (iZ ≫ jX ≫ c)]

variable (P : CochainComplex (Sheaves Z n) ℤ) (m : ℤ) [P.IsStrictlyGE m]
  [CochainComplex.IsStrictlyGE (((CoefficientFibre.coefficientPushforward n iZ).mapHomologicalComplex
    (ComplexShape.up ℤ)).obj P) m]

end Closed

end WeilConjectures.CurveTrace.Trace
end

end
