-- Prove2me | solution 1 for WeilConjectures.Etale.exists_etale_split_unit
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-11-30T19:35:29.830763+00:00
-- url     : https://prove2.me/submissions/0305f17d-d60e-4a9d-8392-45efac6caab1

import Mathlib
import Theorems.hex_81.hex_15.Thm_WeilConjectures_Etale_exists_etale_split_of_sepClosed

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.exists_etale_split_unit`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

open TensorProduct Polynomial

namespace WeilConjectures.Etale

universe u v

section RatPt

variable {A B C : Type u} [CommRing A] [CommRing B] [CommRing C] [Algebra A B] [Module.Finite A B]
  [Algebra B C] [Algebra A C] [IsScalarTower A B C] [Algebra.Etale B C]

end RatPt

section Field

attribute [local instance] Algebra.TensorProduct.rightAlgebra

variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B] [Module.Finite A B]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 400000 in

/-- Étale local splitting with a separating unit -/
theorem _root_.solution {Ω : Type v} [Field Ω] [IsSepClosed Ω] [Algebra A Ω]
    (C : Ideal B → Type u) [∀ q, CommRing (C q)] [∀ q, Algebra B (C q)] [∀ q, Algebra A (C q)]
    [∀ q, IsScalarTower A B (C q)] [∀ q, Algebra.Etale B (C q)] (Q : ∀ q, Ideal (C q))
    (hQ : ∀ q : Ideal B, q.IsPrime → q.comap (algebraMap A B) = RingHom.ker (algebraMap A Ω) →
      (Q q).IsPrime ∧ (Q q).comap (algebraMap B (C q)) = q) :
    ∃ (A' : Type u) (_ : CommRing A') (_ : Algebra A A') (_ : Algebra.Etale A A')
      (_ : A' →ₐ[A] Ω) (n : ℕ) (q : Fin n → Ideal B)
      (h : Fin n → A' ⊗[A] B) (σ : ∀ i, C (q i) →+* Localization.Away (h i)),
      (∀ i, (q i).IsPrime) ∧
      (∀ i, (σ i).comp (algebraMap B (C (q i))) = (algebraMap (A' ⊗[A] B) _).comp
        (algebraMap B (A' ⊗[A] B))) ∧
      (∀ i j, i ≠ j → h i * h j = 0) ∧
      Ideal.span (Set.range h) = ⊤ ∧
      (∀ i, (q i).comap (algebraMap A B) = RingHom.ker (algebraMap A Ω)) := by
  obtain ⟨A₁, _, _, _, φ, a, ha, n, q, h, σ, hqp, hσ, hdisj, hcov, hqover⟩ :=
    exists_etale_split_of_sepClosed C Q hQ
  let A₂ := Localization.Away a
  have : Algebra.Etale A A₂ := Algebra.Etale.comp A A₁ A₂
  have hau : IsUnit (φ.toRingHom a) := Ne.isUnit ha
  let φ₂ : A₂ →ₐ[A] Ω :=
    { IsLocalization.Away.lift a hau with
      commutes' := fun x ↦ by
        change IsLocalization.Away.lift a hau (algebraMap A₁ A₂ (algebraMap A A₁ x)) = _
        rw [IsLocalization.Away.lift_eq]
        exact φ.commutes x }
  let m : A₁ ⊗[A] B →ₐ[A] A₂ ⊗[A] B :=
    Algebra.TensorProduct.map (IsScalarTower.toAlgHom A A₁ A₂) (AlgHom.id A B)
  refine ⟨A₂, inferInstance, inferInstance, inferInstance, φ₂, n, q, fun i ↦ m (h i),
    fun i ↦ (Localization.awayMap m.toRingHom (h i)).comp (σ i), hqp, ?_, ?_, ?_, hqover⟩
  · intro i
    refine RingHom.ext fun b ↦ ?_
    have := RingHom.congr_fun (hσ i) b
    simp only [RingHom.comp_apply] at this
    change Localization.awayMap m.toRingHom (h i) (σ i (algebraMap B _ b)) = _
    rw [this, Localization.awayMap, IsLocalization.Away.map, IsLocalization.map_eq]
    change algebraMap _ _ (m ((1 : A₁) ⊗ₜ b)) = _
    simp [m]
    rfl
  · intro i j hij
    rw [← map_mul, hdisj i j hij, map_zero]
  · have hmem := Ideal.mem_map_of_mem m.toRingHom hcov
    rw [Ideal.map_span, ← Set.range_comp] at hmem
    have hm : m.toRingHom (algebraMap A₁ (A₁ ⊗[A] B) a) =
        algebraMap A₂ (A₂ ⊗[A] B) (algebraMap A₁ A₂ a) := by
      simp [m, Algebra.TensorProduct.algebraMap_apply]
    rw [hm] at hmem
    refine Ideal.eq_top_of_isUnit_mem _ hmem ?_
    exact (IsLocalization.Away.algebraMap_isUnit a).map _

end Field

end WeilConjectures.Etale

end
