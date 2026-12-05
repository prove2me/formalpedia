-- Prove2me | solution 1 for WeilConjectures.P1Proper.LimitDescent.exists_fg_eq_zero_finset
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-11-30T18:52:11.181689+00:00
-- url     : https://prove2.me/submissions/51b02fab-0ff8-4ab1-98f0-4acc58172064

import Mathlib
import Definitions.hex_80.hex_92.Def_WeilConjectures_P1Proper_TensorBaseChangeLimit

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.P1Proper.LimitDescent.exists_fg_eq_zero_finset`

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

/-- Vanishing of finitely many elements descends to a finitely generated subalgebra -/
theorem _root_.solution (M : Type u) [AddCommGroup M] [Module R M] [Module R₀ M]
    [IsScalarTower R₀ R M] {T : Subalgebra R₀ B} (hT : T.FG) {ι : Type*} (s : Finset ι)
    (x : ι → (R ⊗[R₀] T) ⊗[R] M)
    (hx : ∀ i ∈ s, LinearMap.rTensor M (rmap (R := R) T.val).toLinearMap (x i) = 0) :
    ∃ (T' : Subalgebra R₀ B) (h : T ≤ T'), T'.FG ∧ ∀ i ∈ s,
      LinearMap.rTensor M (rmap (R := R) (Subalgebra.inclusion h)).toLinearMap (x i) = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨T, le_rfl, hT, fun _ h ↦ absurd h (Finset.notMem_empty _)⟩
  | insert i s hi ih =>
    obtain ⟨T₁, h₁, hT₁, H₁⟩ := ih fun j hj ↦ hx j (Finset.mem_insert_of_mem hj)
    have hxi : LinearMap.rTensor M (rmap (R := R) T₁.val).toLinearMap
        (LinearMap.rTensor M (rmap (R := R) (Subalgebra.inclusion h₁)).toLinearMap (x i)) = 0 := by
      rw [← LinearMap.comp_apply, ← LinearMap.rTensor_comp, ← AlgHom.comp_toLinearMap,
        rmap_val_comp_inclusion]
      exact hx i (Finset.mem_insert_self i s)
    obtain ⟨T₂, h₂, hT₂, H₂⟩ := exists_fg_eq_zero M hT₁ _ hxi
    refine ⟨T₂, h₁.trans h₂, hT₂, fun j hj ↦ ?_⟩
    rcases Finset.mem_insert.mp hj with rfl | hj
    · rwa [rTensor_rmap_inclusion_trans] at H₂
    · rw [← rTensor_rmap_inclusion_trans M h₁ h₂, H₁ j hj, map_zero]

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
