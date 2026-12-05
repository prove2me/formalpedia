-- Prove2me | solution 1 for WeilConjectures.P1Proper.LimitDescent.exists_fg_lift
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-11-30T18:52:12.33227+00:00
-- url     : https://prove2.me/submissions/e976d576-4043-4edc-9420-7c99018e6916

import Mathlib
import Definitions.hex_80.hex_92.Def_WeilConjectures_P1Proper_TensorBaseChangeLimit

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.P1Proper.LimitDescent.exists_fg_lift`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open TensorProduct

namespace WeilConjectures.P1Proper.LimitDescent

universe u

section Limits

variable {R₀ : Type u} [CommRing R₀] {B : Type u} [CommRing B] [Algebra R₀ B]
  {R : Type u} [CommRing R] [Algebra R₀ R]

/-- An element of a tensor product comes from a finitely generated subalgebra -/
theorem _root_.solution {T₀ : Subalgebra R₀ B} (hT₀ : T₀.FG) (y : R ⊗[R₀] B) :
    ∃ (T : Subalgebra R₀ B) (_ : T₀ ≤ T), T.FG ∧ ∃ x : R ⊗[R₀] T, rmap (R := R) T.val x = y := by
  obtain ⟨A, hA, x, hx⟩ := TensorProduct.Algebra.exists_of_fg (R := R₀) (N := R)
    (TensorProduct.comm R₀ R B y)
  refine ⟨T₀ ⊔ A, le_sup_left, hT₀.sup hA,
    rmap (R := R) (Subalgebra.inclusion le_sup_right) (TensorProduct.comm R₀ A R x), ?_⟩
  have key : ∀ z : A ⊗[R₀] R, rmap (R := R) (T₀ ⊔ A).val
      (rmap (R := R) (Subalgebra.inclusion (le_sup_right : A ≤ T₀ ⊔ A))
        (TensorProduct.comm R₀ A R z)) =
      TensorProduct.comm R₀ B R (LinearMap.rTensor R A.val.toLinearMap z) := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add z w hz hw => simp only [map_add, hz, hw]
    | tmul a r => simp
  rw [key, hx]
  simp

end Limits

section Steps

variable {R₀ : Type u} [CommRing R₀] {B : Type u} [CommRing B] [Algebra R₀ B]
  {R : Type u} [CommRing R] [Algebra R₀ R]
  {S : Type u} [CommRing S] [Algebra R S] [Algebra R₀ S] [IsScalarTower R₀ R S]

end Steps

section Unramified

attribute [local instance] Algebra.TensorProduct.rightAlgebra

variable {R₀ : Type u} [CommRing R₀] {B : Type u} [CommRing B] [Algebra R₀ B]
  {R : Type u} [CommRing R] [Algebra R₀ R]
  {S : Type u} [CommRing S] [Algebra R S] [Algebra R₀ S] [IsScalarTower R₀ R S]

end Unramified

section Flat

variable {R₀ : Type u} [CommRing R₀] {B : Type u} [CommRing B] [Algebra R₀ B]
  {R : Type u} [CommRing R] [Algebra R₀ R]
  {S : Type u} [CommRing S] [Algebra R S]

end Flat

section Main

variable {R₀ : Type u} [CommRing R₀] {B : Type u} [CommRing B] [Algebra R₀ B]
  {R : Type u} [CommRing R] [Algebra R₀ R]
  {S : Type u} [CommRing S] [Algebra R S]

end Main

end WeilConjectures.P1Proper.LimitDescent
end

end
