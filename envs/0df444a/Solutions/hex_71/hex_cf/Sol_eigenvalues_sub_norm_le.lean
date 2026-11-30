-- Prove2me | solution 1 for eigenvalues_sub_norm_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:14:20.280285+00:00
-- url     : https://prove2.me/submissions/857a31f0-009b-4f32-8207-60582f5539ee

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Theorems.hex_9e.hex_06.Thm_le_eigenvalues_of_subspace
public import Theorems.hex_ae.hex_10.Thm_eigenvalues_mul_le_of_coord
public import Theorems.hex_ae.hex_21.Thm_finrank_topSpan
public import Theorems.hex_b8.hex_32.Thm_coord_eq_zero_of_mem_topSpan

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open Module
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
variable {n : ℕ} {T : F →ₗ[ℂ] F}
theorem _root_.solution {S T : F →L[ℂ] F} (hS : (S : F →ₗ[ℂ] F).IsSymmetric)
    (hT : (T : F →ₗ[ℂ] F).IsSymmetric) (hn : finrank ℂ F = n) (k : Fin n) :
    hT.eigenvalues hn k - ‖S - T‖ ≤ hS.eigenvalues hn k := by
  refine le_eigenvalues_of_subspace hS hn k (topSpan hT hn k)
    (by rw [finrank_topSpan]; omega) _ fun x hx => ?_
  have h1 := eigenvalues_mul_le_of_coord hT hn k x
    (fun j hj => coord_eq_zero_of_mem_topSpan hT hn k hx j hj)
  have h2 : |RCLike.re ⟪x, (S - T) x⟫_ℂ| ≤ ‖S - T‖ * ‖x‖ ^ 2 := by
    calc |RCLike.re ⟪x, (S - T) x⟫_ℂ| ≤ ‖⟪x, (S - T) x⟫_ℂ‖ := RCLike.abs_re_le_norm _
      _ ≤ ‖x‖ * ‖(S - T) x‖ := norm_inner_le_norm _ _
      _ ≤ ‖x‖ * (‖S - T‖ * ‖x‖) := by gcongr; exact (S - T).le_opNorm x
      _ = ‖S - T‖ * ‖x‖ ^ 2 := by ring
  have h3 : RCLike.re ⟪x, S x⟫_ℂ = RCLike.re ⟪x, T x⟫_ℂ + RCLike.re ⟪x, (S - T) x⟫_ℂ := by
    simp
  change (hT.eigenvalues hn k - ‖S - T‖) * ‖x‖ ^ 2 ≤ RCLike.re ⟪x, S x⟫_ℂ
  rw [h3]
  have := neg_abs_le (RCLike.re ⟪x, (S - T) x⟫_ℂ)
  have h1' : hT.eigenvalues hn k * ‖x‖ ^ 2 ≤ RCLike.re ⟪x, T x⟫_ℂ := h1
  have e : (hT.eigenvalues hn k - ‖S - T‖) * ‖x‖ ^ 2 =
      hT.eigenvalues hn k * ‖x‖ ^ 2 - ‖S - T‖ * ‖x‖ ^ 2 := by ring
  linarith
