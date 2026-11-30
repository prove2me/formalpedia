-- Prove2me | solution 1 for norm_ge_of_gap
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:14:36.261761+00:00
-- url     : https://prove2.me/submissions/cf6aafd1-9fa8-4d87-ac5c-fe43f4660913

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Theorems.hex_d8.hex_e7.Thm_norm_add_sq_of_mem_orthogonal
public import Theorems.hex_80.hex_89.Thm_norm_sub_smul_apply_sq
public import Theorems.hex_49.hex_0d.Thm_exists_orth_decomp

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open Set Metric Filter Topology Complex
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
theorem _root_.solution {U₀ : E →L[ℂ] E} (hU : U₀ ∈ unitary (E →L[ℂ] E)) {e : ℂ} (he : ‖e‖ = 1)
    (K : Submodule ℂ E) [K.HasOrthogonalProjection] (heig : ∀ k ∈ K, U₀ k = e • k) {z : ℂ}
    {g : ℝ} (hg : 0 ≤ g) (hgap : ∀ x ∈ Kᗮ, g * ‖x‖ ≤ ‖(U₀ - z • 1) x‖) (x : E) :
    min ‖e - z‖ g * ‖x‖ ≤ ‖(U₀ - z • 1) x‖ := by
  obtain ⟨x₀, h₀, x₁, h₁, rfl⟩ := exists_orth_decomp K x
  have hsq := norm_sub_smul_apply_sq hU he heig z h₀ h₁
  have hx := norm_add_sq_of_mem_orthogonal h₀ h₁
  set m := min ‖e - z‖ g
  have hm0 : 0 ≤ m := le_min (norm_nonneg _) hg
  have hm1 : m ≤ ‖e - z‖ := min_le_left _ _
  have hm2 : m ≤ g := min_le_right _ _
  have hg1 := hgap x₁ h₁
  have : (m * ‖x₀ + x₁‖) ^ 2 ≤ ‖(U₀ - z • 1) (x₀ + x₁)‖ ^ 2 := by
    rw [mul_pow, hx, hsq]
    have a1 : m ^ 2 * ‖x₀‖ ^ 2 ≤ ‖e - z‖ ^ 2 * ‖x₀‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hm0 hm1 2) (sq_nonneg _)
    have a2 : m ^ 2 * ‖x₁‖ ^ 2 ≤ ‖(U₀ - z • 1) x₁‖ ^ 2 := by
      have : m * ‖x₁‖ ≤ ‖(U₀ - z • 1) x₁‖ :=
        (mul_le_mul_of_nonneg_right hm2 (norm_nonneg _)).trans hg1
      have := pow_le_pow_left₀ (by positivity) this 2
      rwa [mul_pow] at this
    nlinarith
  exact (pow_le_pow_iff_left₀ (by positivity) (norm_nonneg _) two_ne_zero).1 this
