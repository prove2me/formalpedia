-- Prove2me | solution 1 for WeilConjectures.Etale.isLocalization_rTensor_of_isLocalization
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:21:58.611174+00:00
-- url     : https://prove2.me/submissions/74ff4a81-aed8-450c-9959-df24f21eb8d6

import Mathlib

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.isLocalization_rTensor_of_isLocalization`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

open TensorProduct

namespace WeilConjectures.Etale

/-- Localization commutes with flat base change -/
theorem _root_.solution
    {A B L O : Type*} [CommRing A] [CommRing B] [CommRing L] [CommRing O]
    [Algebra A B] [Algebra A L] [Algebra A O] [Algebra B L] [IsScalarTower A B L]
    [Module.Flat A O] (M : Submonoid B) (hM : M ≤ nonZeroDivisors B) [IsLocalization M L]
    [Algebra (B ⊗[A] O) (L ⊗[A] O)]
    (halg : algebraMap (B ⊗[A] O) (L ⊗[A] O) =
      (Algebra.TensorProduct.map (IsScalarTower.toAlgHom A B L) (AlgHom.id A O)).toRingHom) :
    IsLocalization (Algebra.algebraMapSubmonoid (B ⊗[A] O) M) (L ⊗[A] O) := by
  have hinjBL : Function.Injective (algebraMap B L) := IsLocalization.injective L hM
  have hinj : Function.Injective (algebraMap (B ⊗[A] O) (L ⊗[A] O)) := by
    rw [halg]
    exact Module.Flat.rTensor_preserves_injective_linearMap
      (IsScalarTower.toAlgHom A B L).toLinearMap hinjBL
  have hmap : ∀ (b : B) (o : O),
      algebraMap (B ⊗[A] O) (L ⊗[A] O) (b ⊗ₜ o) = algebraMap B L b ⊗ₜ o := fun b o => by
    rw [halg]; rfl
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨_, b, hb, rfl⟩
    have hu : IsUnit (algebraMap B L b) := IsLocalization.map_units L ⟨b, hb⟩
    have : algebraMap (B ⊗[A] O) (L ⊗[A] O) (algebraMap B (B ⊗[A] O) b) =
        Algebra.TensorProduct.includeLeft (S := A) (algebraMap B L b) := by
      rw [Algebra.TensorProduct.algebraMap_apply, hmap]; rfl
    rw [this]
    exact hu.map _
  · intro z
    induction z using TensorProduct.induction_on with
    | zero => exact ⟨⟨0, 1⟩, by simp⟩
    | tmul l o =>
      obtain ⟨⟨b, s⟩, hbs⟩ := IsLocalization.surj M l
      refine ⟨⟨b ⊗ₜ o, ⟨algebraMap B (B ⊗[A] O) s, s, s.2, rfl⟩⟩, ?_⟩
      simp only
      rw [Algebra.TensorProduct.algebraMap_apply, hmap, hmap, Algebra.TensorProduct.tmul_mul_tmul,
        mul_one, Algebra.algebraMap_self, RingHom.id_apply]
      simp only at hbs
      rw [hbs]
    | add z₁ z₂ h₁ h₂ =>
      obtain ⟨⟨x₁, t₁⟩, e₁⟩ := h₁
      obtain ⟨⟨x₂, t₂⟩, e₂⟩ := h₂
      refine ⟨⟨x₁ * t₂ + x₂ * t₁, t₁ * t₂⟩, ?_⟩
      simp only [Submonoid.coe_mul, map_add, map_mul] at e₁ e₂ ⊢
      rw [← e₁, ← e₂]
      ring
  · intro x y h
    exact ⟨1, by simp [hinj h]⟩

end WeilConjectures.Etale

end
