-- Prove2me | solution 1 for quad_lower
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:15:55.337488+00:00
-- url     : https://prove2.me/submissions/11ce4a30-0c3a-4c80-8f2e-c43d05c2737d

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Theorems.hex_d5.hex_c4.Thm_re_inner_eq_sum_of_eigenbasis
public import Theorems.hex_c8.hex_84.Thm_re_inner_blockSum
public import Theorems.hex_95.hex_15.Thm_abs_re_inner_le
public import Theorems.hex_14.hex_08.Thm_block_split
public import Theorems.hex_3f.hex_96.Thm_amgm_aux

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open Module Filter Topology Set
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
variable {n : ℕ}
omit [FiniteDimensional ℂ F]
theorem _root_.solution {T₀ D R : F →L[ℂ] F} (hT₀ : (T₀ : F →ₗ[ℂ] F).IsSymmetric)
    (u : OrthonormalBasis (Fin n) ℂ F) (ν : Fin n → ℝ) (hu1 : ∀ j, T₀ (u j) = (ν j : ℂ) • u j)
    (Z : Finset (Fin n)) {νk dk g h δ : ℝ} (hg : 0 < g) (hh : 0 ≤ h) (hR : ‖R‖ ≤ δ * h)
    (hZν : ∀ j ∈ Z, ν j = νk) (hZoff : ∀ i ∈ Z, ∀ j ∈ Z, i ≠ j → ⟪u i, D (u j)⟫_ℂ = 0)
    (hZd : ∀ j ∈ Z, dk ≤ RCLike.re ⟪u j, D (u j)⟫_ℂ) (x : F)
    (hx : ∀ j ∉ Z, ⟪u j, x⟫_ℂ ≠ 0 → νk + g ≤ ν j) :
    (νk + h * dk - δ * h - h ^ 2 * (|dk| + 3 * ‖D‖) ^ 2 / (4 * g)) * ‖x‖ ^ 2 ≤
      RCLike.re ⟪x, (T₀ + (h : ℂ) • D + R) x⟫_ℂ := by
  classical
  obtain ⟨hy, hnorm, hznorm⟩ := block_split u Z x
  set z := ∑ i ∈ Z, ⟪u i, x⟫_ℂ • u i
  set y := x - z
  have hxyz : x = y + z := by simp [y]
  have hT : νk * ‖x‖ ^ 2 + g * ‖y‖ ^ 2 ≤ RCLike.re ⟪x, T₀ x⟫_ℂ := by
    rw [show RCLike.re ⟪x, T₀ x⟫_ℂ = RCLike.re ⟪x, (T₀ : F →ₗ[ℂ] F) x⟫_ℂ from rfl,
      re_inner_eq_sum_of_eigenbasis hT₀ u ν hu1 x, ← u.sum_sq_norm_inner_right x,
      ← u.sum_sq_norm_inner_right y, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [hy j]
    by_cases hj : j ∈ Z
    · simp [hj, hZν j hj]
    · simp only [hj, if_false]
      by_cases hc : ⟪u j, x⟫_ℂ = 0
      · simp [hc]
      · have := hx j hj hc
        nlinarith [sq_nonneg ‖⟪u j, x⟫_ℂ‖]
  have hDz : dk * ‖z‖ ^ 2 ≤ RCLike.re ⟪z, D z⟫_ℂ := by
    rw [re_inner_blockSum u D Z _ hZoff, hznorm, Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj => ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (hZd j hj) (by positivity)
  have hy_le : ‖y‖ ≤ ‖x‖ := by
    have : ‖y‖ ^ 2 ≤ ‖x‖ ^ 2 := by rw [hnorm]; nlinarith [sq_nonneg ‖z‖]
    nlinarith [norm_nonneg y, norm_nonneg x]
  have hz_le : ‖z‖ ≤ ‖x‖ := by
    have : ‖z‖ ^ 2 ≤ ‖x‖ ^ 2 := by rw [hnorm]; nlinarith [sq_nonneg ‖y‖]
    nlinarith [norm_nonneg z, norm_nonneg x]
  have hD : RCLike.re ⟪z, D z⟫_ℂ - 3 * ‖D‖ * ‖y‖ * ‖x‖ ≤ RCLike.re ⟪x, D x⟫_ℂ := by
    have e : RCLike.re ⟪x, D x⟫_ℂ = RCLike.re ⟪z, D z⟫_ℂ + RCLike.re ⟪y, D y⟫_ℂ +
        RCLike.re ⟪y, D z⟫_ℂ + RCLike.re ⟪z, D y⟫_ℂ := by
      rw [hxyz]; simp only [map_add, inner_add_left, inner_add_right]; simp; ring
    have h1 := abs_re_inner_le D y y
    have h2 := abs_re_inner_le D y z
    have h3 := abs_re_inner_le D z y
    have hDn := norm_nonneg D
    have hyn := norm_nonneg y
    have b1 : ‖D‖ * ‖y‖ * ‖y‖ ≤ ‖D‖ * ‖y‖ * ‖x‖ :=
      mul_le_mul_of_nonneg_left hy_le (by positivity)
    have b2 : ‖D‖ * ‖y‖ * ‖z‖ ≤ ‖D‖ * ‖y‖ * ‖x‖ :=
      mul_le_mul_of_nonneg_left hz_le (by positivity)
    have b3 : ‖D‖ * ‖z‖ * ‖y‖ ≤ ‖D‖ * ‖y‖ * ‖x‖ := by nlinarith
    rw [e]
    linarith [neg_abs_le (RCLike.re ⟪y, D y⟫_ℂ), neg_abs_le (RCLike.re ⟪y, D z⟫_ℂ),
      neg_abs_le (RCLike.re ⟪z, D y⟫_ℂ)]
  have hRx : -(δ * h * ‖x‖ ^ 2) ≤ RCLike.re ⟪x, R x⟫_ℂ := by
    have := abs_re_inner_le R x x
    have : ‖R‖ * ‖x‖ * ‖x‖ ≤ δ * h * ‖x‖ ^ 2 := by
      rw [mul_assoc, ← sq]; exact mul_le_mul_of_nonneg_right hR (by positivity)
    linarith [neg_abs_le (RCLike.re ⟪x, R x⟫_ℂ)]
  have e : RCLike.re ⟪x, (T₀ + (h : ℂ) • D + R) x⟫_ℂ =
      RCLike.re ⟪x, T₀ x⟫_ℂ + h * RCLike.re ⟪x, D x⟫_ℂ + RCLike.re ⟪x, R x⟫_ℂ := by
    simp
  rw [e]
  have hz2 : ‖z‖ ^ 2 = ‖x‖ ^ 2 - ‖y‖ ^ 2 := by linarith
  have hdk : -(|dk| * ‖y‖ * ‖x‖) ≤ -(dk * ‖y‖ ^ 2) := by
    have : dk * ‖y‖ ^ 2 ≤ |dk| * ‖y‖ * ‖x‖ := by
      calc dk * ‖y‖ ^ 2 ≤ |dk| * ‖y‖ ^ 2 := by
            exact mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
        _ = |dk| * ‖y‖ * ‖y‖ := by ring
        _ ≤ |dk| * ‖y‖ * ‖x‖ := mul_le_mul_of_nonneg_left hy_le (by positivity)
    linarith
  have ham := amgm_aux (h := h) (M := |dk| + 3 * ‖D‖) (X := ‖x‖) (Y := ‖y‖) hg
  have hhD := mul_le_mul_of_nonneg_left hD hh
  have hhDz := mul_le_mul_of_nonneg_left hDz hh
  rw [hz2] at hhDz
  have hhk := mul_le_mul_of_nonneg_left hdk hh
  nlinarith
