-- Prove2me | solution 1 for WeilConjectures.Etale.finite_H_const_fibre_smooth_affine_curve
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T03:41:09.426859+00:00
-- url     : https://prove2.me/submissions/9ed11d17-ce58-4ff4-8902-5bc03217095e

import Mathlib
import Theorems.hex_5c.hex_36.Thm_WeilConjectures_Etale_finite_H_const_smooth_affine_curve_of_isSepClosed

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.finite_H_const_fibre_smooth_affine_curve`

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
  exact WeilConjectures.Etale.finite_H_const_smooth_affine_curve_of_isSepClosed c G hOrder q
end

end
