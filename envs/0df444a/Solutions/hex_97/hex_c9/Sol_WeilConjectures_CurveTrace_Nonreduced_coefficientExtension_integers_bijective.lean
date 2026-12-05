-- Prove2me | solution 1 for WeilConjectures.CurveTrace.Nonreduced.coefficientExtension_integers_bijective
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T02:33:13.786447+00:00
-- url     : https://prove2.me/submissions/b9441399-9841-468d-a6f4-a51eda58fe04

import Mathlib
import Theorems.hex_ea.hex_ca.Thm_WeilConjectures_CurveTrace_Nonreduced_coefficientInsertion_integers_isIso

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.CurveTrace.Nonreduced.coefficientExtension_integers_bijective`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false
noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.PoincareDuality.TraceFK (compactH)
open scoped TensorProduct

namespace WeilConjectures.CurveTrace.Nonreduced

private abbrev Integers := ULift.{1} ℤ

private def leftIntegerTensor (A : Type 1) [AddCommGroup A] :
    Integers ⊗[ℤ] A ≃ₗ[ℤ] A :=
  (TensorProduct.congr
    (AddEquiv.toIntLinearEquiv (AddEquiv.ulift : Integers ≃+ ℤ)) (LinearEquiv.refl ℤ A)).trans
    (TensorProduct.lid ℤ A)

private theorem leftIntegerTensor_tmul (A : Type 1) [AddCommGroup A]
    (z : Integers) (a : A) :
    leftIntegerTensor A (z ⊗ₜ[ℤ] a) = z.down • a := by
  change TensorProduct.lid ℤ A (z.down ⊗ₜ[ℤ] a) = _
  exact TensorProduct.lid_tmul a z.down

/-- The coefficient extension is bijective for the coefficient group $\mathbb Z$ -/
theorem _root_.solution {X P : Scheme.{0}}
    (j : X ⟶ P) [IsOpenImmersion j] (n : ℕ) :
    Function.Bijective (coefficientExtension j n (ULift.{1} ℤ)) := by
  let u := coefficientInsertion X n Integers (ULift.up 1)
  have : IsIso u := coefficientInsertion_integers_isIso X n
  let H := compactH j 2
  let G := HcTwo j n
  let T := leftIntegerTensor G
  have eq (x : Integers ⊗[ℤ] G) : coefficientExtension j n Integers x = H.map u (T x) := by
    refine TensorProduct.induction_on x (by simp) (fun a z => ?_) (fun x y hx hy => ?_)
    · change (coefficientPairing j n Integers a) z = H.map u (T (a ⊗ₜ[ℤ] z))
      rw [show T (a ⊗ₜ[ℤ] z) = a.down • z from leftIntegerTensor_tmul G a z]
      have ha : a = a.down • (ULift.up 1 : Integers) := by
        apply ULift.down_injective
        exact (mul_one a.down).symm
      have hp : (coefficientPairing j n Integers a) z =
          a.down • (coefficientPairing j n Integers (ULift.up 1)) z := by
        calc
          _ = (coefficientPairing j n Integers (a.down • (ULift.up 1 : Integers))) z :=
            congrArg (fun a => (coefficientPairing j n Integers a) z) ha
          _ = _ := by rw [map_zsmul, AddMonoidHom.zsmul_apply]
      rw [hp, map_zsmul] <;> rfl
    · rw [map_add, map_add, map_add, hx, hy]
  have h := (ConcreteCategory.bijective_of_isIso (H.map u)).comp T.bijective
  exact (funext eq).symm ▸ h

end WeilConjectures.CurveTrace.Nonreduced
end

end
