-- Prove2me | solution 1 for WeilConjectures.PoincareDuality.TrC2.mem_range_of_tors
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T22:47:06.774364+00:00
-- url     : https://prove2.me/submissions/24e73969-17ad-48a0-8f81-aa8da6f243ab

import Mathlib
import Definitions.hex_51.hex_a3.Def_WeilConjectures_PoincareDuality_CurveDualityAux

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.PoincareDuality.TrC2.mem_range_of_tors`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.PoincareDuality.TrC2

open WeilConjectures.Etale WeilConjectures.PoincareDuality WeilConjectures.PoincareDuality.ExtQ

set_option backward.isDefEq.respectTransparency.types false

variable (ℓ : ℕ) [Fact ℓ.Prime]

section Alg

/-- A torsion element of $\mathbb Q_\ell/\mathbb Z_\ell$ lies in the image of a level of the right size -/
theorem _root_.solution {A B : Type*} [AddCommGroup A] [AddCommGroup B] (eA : A ≃+ QlZl ℓ)
    (ν : ℕ) (ι : B →+ A) (hι : Function.Injective ι) (hc : Nat.card B = ℓ ^ (ν + 1))
    (hk : ∀ b : B, ℓ ^ (ν + 1) • b = 0) (a : A) (ha : ℓ ^ (ν + 1) • a = 0) : ∃ b, ι b = a := by
  let T := {a : A // ℓ ^ (ν + 1) • a = 0}
  have e1 : T ≃ {q : QlZl ℓ // ℓ ^ (ν + 1) • q = 0} :=
    eA.toEquiv.subtypeEquiv fun a => by
      change _ ↔ ℓ ^ (ν + 1) • eA a = 0
      rw [← map_nsmul, AddEquiv.map_eq_zero_iff]
  have hT : Nat.card T = ℓ ^ (ν + 1) := by
    rw [Nat.card_congr (e1.trans (CurveDu.torsEquiv ℓ ν).symm), Nat.card_zmod]
  haveI : Finite T := Nat.finite_of_card_ne_zero (by
    rw [hT]; exact pow_ne_zero _ (Fact.out : ℓ.Prime).ne_zero)
  let ιT : B → T := fun b => ⟨ι b, by rw [← map_nsmul, hk, map_zero]⟩
  have hinj : Function.Injective ιT := fun b b' h => hι (congrArg Subtype.val h)
  obtain ⟨b, hb⟩ := (hinj.bijective_of_nat_card_le (by rw [hT, hc])).2 ⟨a, ha⟩
  exact ⟨b, congrArg Subtype.val hb⟩

end Alg

section Transport

variable {X X'' D : Scheme.{0}} (i : D ⟶ X) [IsClosedImmersion i] (f : X'' ⟶ X) [IsFinite f]
  [AlgebraicGeometry.Etale (pullback.fst (jCompl i) f)] [IsFinite (pullback.fst (jCompl i) f)]

end Transport

section C2

variable {K : Type} [Field K] [IsAlgClosed K]
  {Cb : Scheme.{0}} [IsIntegral Cb] (c : Cb ⟶ Spec (.of K)) [IsProper c]
  [SmoothOfRelativeDimension 1 c] {D : Scheme.{0}} (i : D ⟶ Cb) [IsClosedImmersion i]
  [IsFinite (i ≫ c)]

end C2

end WeilConjectures.PoincareDuality.TrC2
end

end
