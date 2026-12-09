-- Prove2me | solution 1 for DiazModulus.hankel_ker_generators_dependent_of_not_two_by_three_configuration
-- status  : ACCEPTED   (prove)
-- author  : @carlok
-- created : 2026-12-09T13:32:26.948953+00:00
-- url     : https://prove2.me/submissions/1972469c-b680-44a9-b466-7129f3fad78c

import Mathlib
import Theorems.hex_3d.hex_2c.Thm_DiazModulus_two_mul_finrank_le_two_mul_finrank_inf_hankel_ker_add_rank
import Theorems.hex_59.hex_38.Thm_DiazModulus_two_by_three_configuration_of_pencil_kernel

open Polynomial

namespace DiazModulus

theorem hankel_ker_generators_dependent_of_not_two_by_three_configuration_aux_finrank_degreeLT {k : Type*} [Field k] (n : ℕ) :
    Module.finrank k ↥(degreeLT k n) = n := by
  rw [(degreeLTEquiv k n).finrank_eq]; simp

instance hankel_ker_generators_dependent_of_not_two_by_three_configuration_aux_fd {k : Type*} [Field k] (n : ℕ) :
    FiniteDimensional k ↥(degreeLT k n) :=
  LinearEquiv.finiteDimensional (degreeLTEquiv k n).symm

theorem hankel_ker_generators_dependent_of_not_two_by_three_configuration_aux_finrank_map {k : Type*} [Field k] {w : k[X]} (hw : w ≠ 0)
    (Z : Submodule k k[X]) :
    Module.finrank k ↥(Z.map (LinearMap.mulLeft k w)) = Module.finrank k Z :=
  (Submodule.equivMapOfInjective _ (mul_right_injective₀ hw) Z).finrank_eq.symm

/-- From a Hankel kernel `w · P_{m−ρ}` of some `ψ ∈ (F²)^⊥`, the space
`K_w = {z ∈ P_{m−ρ} : w z ∈ F}` satisfies `2n ≤ 2 dim K_w + ρ`. -/
theorem hankel_ker_generators_dependent_of_not_two_by_three_configuration_aux_bound {k : Type*} [Field k] (m ρ : ℕ) (hρ : ρ ≤ m)
    (F : Submodule k k[X]) (hF : F ≤ degreeLT k (m + 1))
    (ψ : k[X] →ₗ[k] k) (hψ : ∀ f ∈ F * F, ψ f = 0) (w : k[X]) (hw : w ≠ 0)
    (hk : ∀ f : k[X], (f ∈ degreeLT k (m + 1) ∧ ∀ g ∈ degreeLT k (m + 1), ψ (f * g) = 0) ↔
      ∃ z ∈ degreeLT k (m + 1 - ρ), f = w * z) :
    2 * Module.finrank k F ≤
      2 * Module.finrank k ↥(degreeLT k (m + 1 - ρ) ⊓ F.comap (LinearMap.mulLeft k w)) + ρ := by
  set P := degreeLT k (m + 1 - ρ)
  set Ker := P.map (LinearMap.mulLeft k w)
  have hKer : ∀ f : k[X], f ∈ Ker ↔
      (f ∈ degreeLT k (m + 1) ∧ ∀ g ∈ degreeLT k (m + 1), ψ (f * g) = 0) := by
    intro f
    rw [hk]
    simp only [Ker, Submodule.mem_map, LinearMap.mulLeft_apply]
    constructor
    · rintro ⟨z, hz, rfl⟩; exact ⟨z, hz, rfl⟩
    · rintro ⟨z, hz, rfl⟩; exact ⟨z, hz, rfl⟩
  have h := two_mul_finrank_le_two_mul_finrank_inf_hankel_ker_add_rank m F Ker hF ψ hψ hKer
  have hdK : Module.finrank k Ker = m + 1 - ρ := by
    rw [hankel_ker_generators_dependent_of_not_two_by_three_configuration_aux_finrank_map hw, hankel_ker_generators_dependent_of_not_two_by_three_configuration_aux_finrank_degreeLT]
  have hmeet : F ⊓ Ker = (P ⊓ F.comap (LinearMap.mulLeft k w)).map (LinearMap.mulLeft k w) := by
    ext f
    simp only [Ker, Submodule.mem_inf, Submodule.mem_map, Submodule.mem_comap,
      LinearMap.mulLeft_apply]
    constructor
    · rintro ⟨hf, z, hz, rfl⟩; exact ⟨z, ⟨hz, hf⟩, rfl⟩
    · rintro ⟨z, ⟨hz, hf⟩, rfl⟩; exact ⟨hf, z, hz, rfl⟩
  rw [hmeet, hankel_ker_generators_dependent_of_not_two_by_three_configuration_aux_finrank_map hw, hdK] at h
  omega

/-- Step 2: without a configuration, two `ψ ∈ (F²)^⊥` of the same rank `ρ` have proportional
kernel generators. -/
theorem hankel_ker_generators_dependent_of_not_two_by_three_configuration {k : Type*} [Field k] (n m ρ : ℕ) (hn : 6 ≤ n) (hm : m = 2 * n - 4) (hρ : ρ ≤ m)
    (F : Submodule k k[X]) (hF : F ≤ degreeLT k (m + 1)) (hdim : Module.finrank k F = n)
    (hnc : ¬ ∃ (x : Fin 2 → k[X]) (y : Fin 3 → k[X]), LinearIndependent k x ∧ LinearIndependent k y ∧ ∀ i j, x i * y j ∈ F)
    (ψ₁ ψ₂ : k[X] →ₗ[k] k) (h₁ : ∀ f ∈ F * F, ψ₁ f = 0) (h₂ : ∀ f ∈ F * F, ψ₂ f = 0)
    (w₁ w₂ : k[X]) (hw₁ : w₁ ≠ 0) (hw₂ : w₂ ≠ 0)
    (hk₁ : ∀ f : k[X], (f ∈ degreeLT k (m + 1) ∧ ∀ g ∈ degreeLT k (m + 1), ψ₁ (f * g) = 0) ↔ ∃ z ∈ degreeLT k (m + 1 - ρ), f = w₁ * z)
    (hk₂ : ∀ f : k[X], (f ∈ degreeLT k (m + 1) ∧ ∀ g ∈ degreeLT k (m + 1), ψ₂ (f * g) = 0) ↔ ∃ z ∈ degreeLT k (m + 1 - ρ), f = w₂ * z) :
    ¬ LinearIndependent k ![w₁, w₂] := by
  intro hw
  apply hnc
  set P := degreeLT k (m + 1 - ρ)
  set K₁ := P ⊓ F.comap (LinearMap.mulLeft k w₁)
  set K₂ := P ⊓ F.comap (LinearMap.mulLeft k w₂)
  have b₁ : 2 * Module.finrank k F ≤ 2 * Module.finrank k K₁ + ρ :=
    hankel_ker_generators_dependent_of_not_two_by_three_configuration_aux_bound m ρ hρ F hF ψ₁ h₁ w₁ hw₁ hk₁
  have b₂ : 2 * Module.finrank k F ≤ 2 * Module.finrank k K₂ + ρ :=
    hankel_ker_generators_dependent_of_not_two_by_three_configuration_aux_bound m ρ hρ F hF ψ₂ h₂ w₂ hw₂ hk₂
  have hsi := Submodule.finrank_sup_add_finrank_inf_eq K₁ K₂
  have hsup : Module.finrank k ↥(K₁ ⊔ K₂) ≤ m + 1 - ρ := by
    rw [← hankel_ker_generators_dependent_of_not_two_by_three_configuration_aux_finrank_degreeLT (k := k) (m + 1 - ρ)]
    exact Submodule.finrank_mono (sup_le inf_le_left inf_le_left)
  rw [hdim] at b₁ b₂
  refine two_by_three_configuration_of_pencil_kernel F w₁ w₂ hw (K₁ ⊓ K₂) (by omega) ?_
  intro z hz
  exact ⟨hz.1.2, hz.2.2⟩

end DiazModulus

open Polynomial in
open DiazModulus in
theorem solution {k : Type*} [Field k] (n m ρ : ℕ) (hn : 6 ≤ n) (hm : m = 2 * n - 4) (hρ : ρ ≤ m)
    (F : Submodule k k[X]) (hF : F ≤ degreeLT k (m + 1)) (hdim : Module.finrank k F = n)
    (hnc : ¬ ∃ (x : Fin 2 → k[X]) (y : Fin 3 → k[X]), LinearIndependent k x ∧ LinearIndependent k y ∧ ∀ i j, x i * y j ∈ F)
    (ψ₁ ψ₂ : k[X] →ₗ[k] k) (h₁ : ∀ f ∈ F * F, ψ₁ f = 0) (h₂ : ∀ f ∈ F * F, ψ₂ f = 0)
    (w₁ w₂ : k[X]) (hw₁ : w₁ ≠ 0) (hw₂ : w₂ ≠ 0)
    (hk₁ : ∀ f : k[X], (f ∈ degreeLT k (m + 1) ∧ ∀ g ∈ degreeLT k (m + 1), ψ₁ (f * g) = 0) ↔ ∃ z ∈ degreeLT k (m + 1 - ρ), f = w₁ * z)
    (hk₂ : ∀ f : k[X], (f ∈ degreeLT k (m + 1) ∧ ∀ g ∈ degreeLT k (m + 1), ψ₂ (f * g) = 0) ↔ ∃ z ∈ degreeLT k (m + 1 - ρ), f = w₂ * z) :
    ¬ LinearIndependent k ![w₁, w₂] :=
  DiazModulus.hankel_ker_generators_dependent_of_not_two_by_three_configuration n m ρ hn hm hρ F hF hdim hnc ψ₁ ψ₂ h₁ h₂ w₁ w₂ hw₁ hw₂ hk₁ hk₂
