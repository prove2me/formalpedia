-- Prove2me | solution 1 for WeilConjectures.CurveTrace.Trace.closedShriekPhiAb_coh
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T10:50:02.448438+00:00
-- url     : https://prove2.me/submissions/8f2e9dc1-9430-4587-8e37-98f463c7a97b

import Mathlib
import Theorems.hex_b3.hex_18.Thm_WeilConjectures_CurveTrace_Trace_closedShriekPsi_naturality
import Theorems.hex_d5.hex_7f.Thm_WeilConjectures_CurveTrace_Trace_closedShriek_B
import Theorems.hex_51.hex_cc.Thm_WeilConjectures_CurveTrace_Twist_bcMap_descent

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.CurveTrace.Trace.closedShriekPhiAb_coh`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option Elab.async false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale CategoryTheory.Abelian

namespace WeilConjectures.CurveTrace.Trace

open CoefficientComplex CoefficientComplex.Coefficients FrameClass.DerivedLocal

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

variable (σ : Xb ⟶ Xb) (σZ : Zb ⟶ Zb) (F : Ub ⟶ Ub) (FZ : Zh ⟶ Zh)
  (Hι : IsPullback F ι ι σ) (HιZ : IsPullback FZ ιZ ιZ σZ) (Hib : IsPullback σZ ib ib σ)
  (H' : IsPullback FZ ip ip F)

variable {Z U : Scheme.{0}} (iZ : Z ⟶ U) (π : Ub ⟶ U) (πZ : Zh ⟶ Z) (H : IsPullback πZ ip iZ π)

variable (hπ : F ≫ π = π) (hπZ : FZ ≫ πZ = πZ)

set_option maxHeartbeats 400000 in
include H' in

/-- The closed comparison is compatible with Frobenius-type maps, abelian sheaves -/
theorem _root_.solution (G : SmallEtaleAbelianSheaf Z) :
    (smallEtalePullback σ).map (closedShriekPhiAb ι ib ip ιZ S1 iZ π πZ H G) ≫
        (bcMap Hib).app ((shriek ιZ).obj ((smallEtalePullback πZ).obj G)) ≫
        (smallEtalePushforward ib).map (closedShriekBetaAb ιZ σZ FZ HιZ πZ hπZ G) =
      closedShriekBetaAb ι σ F Hι π hπ ((smallEtalePushforward iZ).obj G) ≫
        closedShriekPhiAb ι ib ip ιZ S1 iZ π πZ H G := by
  have hd := Twist.bcMap_descent H F FZ H' hπ hπZ G
  have hB := closedShriek_B ι ib ip ιZ S1 σ σZ F FZ Hι HιZ Hib H' ((smallEtalePullback πZ).obj G)
  have nS := (ParallelComponents.Pasting.shriekCartesianIso ι σ F ι Hι).hom.naturality
    ((bcMap H).app G)
  have nP := closedShriekPsi_naturality ι ib ip ιZ S1 ((PullbackCoh.descIso πZ FZ hπZ).hom.app G)
  simp only [Functor.comp_map, Functor.comp_obj] at nS nP
  simp only [closedShriekPhiAb, closedShriekBetaAb, CategoryTheory.Functor.map_comp, Category.assoc]
  rw [← CategoryTheory.Functor.map_comp_assoc (shriek ι)
      ((PullbackCoh.descIso π F hπ).hom.app ((smallEtalePushforward iZ).obj G)) ((bcMap H).app G),
    ← hd]
  simp only [CategoryTheory.Functor.map_comp, Category.assoc]
  rw [← reassoc_of% nS, nP, ← reassoc_of% hB]

end ClosedR1Ab

section ClosedR1Lambda

variable (n : ℕ)

variable {Xb Ub Zb Zh Z U : Scheme.{0}} (ι : Ub ⟶ Xb) [IsOpenImmersion ι] (ib : Zb ⟶ Xb)
  [IsClosedImmersion ib] (ip : Zh ⟶ Ub) [IsClosedImmersion ip] (ιZ : Zh ⟶ Zb)
  [IsOpenImmersion ιZ] (S1 : IsPullback ip ιZ ι ib)
  (iZ : Z ⟶ U) (π : Ub ⟶ U) (πZ : Zh ⟶ Z) (H : IsPullback πZ ip iZ π)

variable (σ : Xb ⟶ Xb)
  [IsIso σ]
  (σZ : Zb ⟶ Zb)
  [IsIso σZ]
  (F : Ub ⟶ Ub)
  (FZ : Zh ⟶ Zh)
  (Hι : IsPullback F ι ι σ)
  (HιZ : IsPullback FZ ιZ ιZ σZ)
  (H' : IsPullback FZ ip ip F)
  (hπ : F ≫ π = π)
  (hπZ : FZ ≫ πZ = πZ)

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
