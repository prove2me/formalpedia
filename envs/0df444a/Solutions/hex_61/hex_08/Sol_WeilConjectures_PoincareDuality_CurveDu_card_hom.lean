-- Prove2me | solution 1 for WeilConjectures.PoincareDuality.CurveDu.card_hom
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T17:26:13.982606+00:00
-- url     : https://prove2.me/submissions/fa3f8464-3aaa-4552-868c-6af9e0b825b1

import Mathlib
import Definitions.hex_51.hex_a3.Def_WeilConjectures_PoincareDuality_CurveDualityAux

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.PoincareDuality.CurveDu.card_hom`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.PoincareDuality.CurveDu

open WeilConjectures.Etale WeilConjectures.PoincareDuality.ExtQ WeilConjectures.PoincareDuality.CurveTr

set_option backward.isDefEq.respectTransparency.types false

variable (ℓ : ℕ) [Fact ℓ.Prime]

/-- Homomorphisms from a cyclic group to the coefficients -/
theorem _root_.solution {B : Type*} [AddCommGroup B] (ν : ℕ) (e : B ≃+ ZMod (ℓ ^ (ν + 1))) :
    Nat.card (B →+ QlZl ℓ) = ℓ ^ (ν + 1) := by
  let e1 : (B →+ QlZl ℓ) ≃ (ZMod (ℓ ^ (ν + 1)) →+ QlZl ℓ) :=
    { toFun := fun f ↦ f.comp e.symm.toAddMonoidHom
      invFun := fun g ↦ g.comp e.toAddMonoidHom
      left_inv := fun f ↦ by ext x; simp
      right_inv := fun g ↦ by ext x; simp }
  let e2 : (ZMod (ℓ ^ (ν + 1)) →+ QlZl ℓ) ≃
      {f : ℤ →+ QlZl ℓ // f ((ℓ ^ (ν + 1) : ℕ) : ℤ) = 0} :=
    (ZMod.lift (ℓ ^ (ν + 1))).symm
  let e3 : {f : ℤ →+ QlZl ℓ // f ((ℓ ^ (ν + 1) : ℕ) : ℤ) = 0} ≃
      {q : QlZl ℓ // ℓ ^ (ν + 1) • q = 0} :=
    Equiv.subtypeEquiv (zmultiplesHom (QlZl ℓ)).symm (fun f ↦ by
      rw [zmultiplesHom_symm_apply, ← map_nsmul, nsmul_one])
  rw [Nat.card_congr (e1.trans (e2.trans (e3.trans (torsEquiv ℓ ν).symm))), Nat.card_zmod]

variable {K : Type} [Field K] [IsAlgClosed K]
  {Cb : Scheme.{0}} [IsIntegral Cb] (c : Cb ⟶ Spec (.of K)) [IsProper c]
  [SmoothOfRelativeDimension 1 c] {D : Scheme.{0}} (i : D ⟶ Cb) [IsClosedImmersion i]
  [IsFinite (i ≫ c)]

end WeilConjectures.PoincareDuality.CurveDu
end

end
