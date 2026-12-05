-- Prove2me | solution 1 for WeilConjectures.Etale.finite_H_const_smooth_affine_curve_of_isSepClosed
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T03:39:53.384691+00:00
-- url     : https://prove2.me/submissions/e15397ad-264a-4971-8294-8b29dca6287d

import Mathlib
import Theorems.hex_fa.hex_6a.Thm_WeilConjectures_Etale_bijective_pullbackH_algebraicClosure
import Theorems.hex_c7.hex_40.Thm_WeilConjectures_Etale_finite_H_const_smooth_affine_curve_of_isAlgClosed

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.finite_H_const_smooth_affine_curve_of_isSepClosed`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

open WeilConjectures WeilConjectures.Etale in

/-- Finiteness of étale cohomology of an affine smooth curve over a separably closed field -/
theorem _root_.solution
    {K : Type} [Field K] [IsSepClosed K] {X : Scheme.{0}} [IsAffine X] (c : X ⟶ Spec (CommRingCat.of K)) [SmoothOfRelativeDimension 1 c]
    (G : Type) [AddCommGroup G] [Finite G] (hOrder : (Nat.card G : K) ≠ 0) (q : ℕ) :
    Finite ((const X (AddCommGrpCat.of (ULift.{1} G))).H q) := by
  have hOrder' : (Nat.card G : AlgebraicClosure K) ≠ 0 := by
    rw [← map_natCast (algebraMap K (AlgebraicClosure K))]
    exact (map_ne_zero _).2 hOrder
  have hbc := AlgebraicGeometry.smoothOfRelativeDimension_isStableUnderBaseChange (n := 1)
  have hsm : SmoothOfRelativeDimension 1 (pullback.snd c
      (Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K))))) :=
    MorphismProperty.pullback_snd _ _ inferInstance
  have hY := WeilConjectures.Etale.finite_H_const_smooth_affine_curve_of_isAlgClosed
    (pullback.snd c (Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K))))) G hOrder' q
  exact Finite.of_injective _
    (WeilConjectures.Etale.bijective_pullbackH_algebraicClosure K c _ q).1
end

end
