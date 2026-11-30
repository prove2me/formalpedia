-- Prove2me | solution 1 for norm_ge_of_first_order
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:17:18.933169+00:00
-- url     : https://prove2.me/submissions/55ca5f57-2805-4d1a-9348-71d4a28bd76e

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Theorems.hex_96.hex_7a.Thm_norm_le_one_of_mem_unitary
public import Theorems.hex_d8.hex_e7.Thm_norm_add_sq_of_mem_orthogonal
public import Theorems.hex_80.hex_89.Thm_norm_sub_smul_apply_sq
public import Theorems.hex_0f.hex_70.Thm_first_order_bound
public import Theorems.hex_54.hex_be.Thm_combine_gap_bounds
public import Theorems.hex_49.hex_0d.Thm_exists_orth_decomp

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open Set Metric Filter Topology Complex
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
theorem _root_.solution {W U₀ L₀ : E →L[ℂ] E} (hU : U₀ ∈ unitary (E →L[ℂ] E))
    {e u : ℂ} (he : ‖e‖ = 1) (K : Submodule ℂ E) [K.HasOrthogonalProjection]
    (heig : ∀ k ∈ K, U₀ k = e • k) {σ h ρ lam Λ g : ℝ} (hσ : σ ^ 2 = 1) (hu : σ * u.im ≤ 0)
    (hR : ‖W - U₀ - ((σ * h : ℝ) : ℂ) • (I • (U₀ * L₀))‖ ≤ h * ρ)
    (hpos : ∀ k ∈ K, lam * ‖k‖ ^ 2 ≤ RCLike.re ⟪k, L₀ k⟫_ℂ) (hΛ : ‖L₀‖ ≤ Λ) (hh : 0 ≤ h)
    (hg : 0 < g) (hlam : 0 < lam) (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ lam / 4)
    (hhs : h * (lam + Λ) * (Λ + ρ) ≤ g * lam / 4)
    (hgap : ∀ x ∈ Kᗮ, g * ‖x‖ ≤ ‖(U₀ - (e * u) • 1) x‖) (x : E) :
    h * g * lam / (2 * (g + h * (lam + Λ))) * ‖x‖ ≤ ‖(W - (e * u) • 1) x‖ := by
  obtain ⟨x₀, h₀, x₁, h₁, rfl⟩ := exists_orth_decomp K x
  have hΛ0 : 0 ≤ Λ := (norm_nonneg _).trans hΛ
  have hU1 : ‖U₀‖ ≤ 1 := norm_le_one_of_mem_unitary hU
  set z := e * u
  set N := ‖(W - z • 1) (x₀ + x₁)‖
  -- `‖W - U₀‖ ≤ h (Λ + ρ)`
  have hWU : ‖W - U₀‖ ≤ h * (Λ + ρ) := by
    have h1 : W - U₀ = (W - U₀ - ((σ * h : ℝ) : ℂ) • (I • (U₀ * L₀))) +
        ((σ * h : ℝ) : ℂ) • (I • (U₀ * L₀)) := by abel
    have hσ1 : |σ| = 1 := by
      have : |σ| ^ 2 = 1 := by rw [sq_abs, hσ]
      nlinarith [abs_nonneg σ]
    have h2 : ‖((σ * h : ℝ) : ℂ) • (I • (U₀ * L₀))‖ ≤ h * Λ := by
      rw [norm_smul, norm_smul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_mul, hσ1, one_mul, abs_of_nonneg hh]
      exact mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans
        (by nlinarith [norm_nonneg U₀, norm_nonneg L₀])) hh
    rw [h1]
    refine (norm_add_le _ _).trans ?_
    linarith
  -- zeroth-order bound
  have hb1 : g * ‖x₁‖ - h * (Λ + ρ) * ‖x₀ + x₁‖ ≤ N := by
    have hsq := norm_sub_smul_apply_sq hU he heig z h₀ h₁
    have hge : ‖(U₀ - z • 1) x₁‖ ≤ ‖(U₀ - z • 1) (x₀ + x₁)‖ := by
      refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
      rw [hsq]; nlinarith [sq_nonneg (‖e - z‖ * ‖x₀‖)]
    have hsplit : (W - z • 1) (x₀ + x₁) = (U₀ - z • 1) (x₀ + x₁) + (W - U₀) (x₀ + x₁) := by
      simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.one_apply]
      abel
    have h3 : ‖(U₀ - z • 1) (x₀ + x₁)‖ - ‖(W - U₀) (x₀ + x₁)‖ ≤ N := by
      have := norm_sub_norm_le ((U₀ - z • 1) (x₀ + x₁)) (-(W - U₀) (x₀ + x₁))
      rw [norm_neg, sub_neg_eq_add, ← hsplit] at this
      exact this
    have h4 : ‖(W - U₀) (x₀ + x₁)‖ ≤ h * (Λ + ρ) * ‖x₀ + x₁‖ :=
      ((W - U₀).le_opNorm _).trans (mul_le_mul_of_nonneg_right hWU (norm_nonneg _))
    linarith [hgap x₁ h₁]
  -- first-order bound
  have hb2 : h * (lam * ‖x₀‖ - Λ * ‖x₁‖ - ρ * ‖x₀ + x₁‖) ≤ N := by
    have hfo := first_order_bound hU he rfl heig hσ hu hR hpos hΛ hh h₀ h₁
    rcases (norm_nonneg x₀).lt_or_eq with hpos0 | hzero
    · exact le_of_mul_le_mul_left hfo hpos0
    · rw [← hzero]
      have : 0 ≤ N := norm_nonneg _
      nlinarith [mul_nonneg hh (mul_nonneg hΛ0 (norm_nonneg x₁)),
        mul_nonneg hh (mul_nonneg hρ0 (norm_nonneg (x₀ + x₁)))]
  exact combine_gap_bounds (norm_nonneg _) (norm_nonneg _)
    (norm_add_sq_of_mem_orthogonal h₀ h₁).symm (norm_nonneg _) hg hh hlam hΛ0 hρ hhs hb1 hb2
