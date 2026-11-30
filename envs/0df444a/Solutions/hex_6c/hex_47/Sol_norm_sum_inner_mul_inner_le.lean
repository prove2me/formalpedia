-- Prove2me | solution 1 for norm_sum_inner_mul_inner_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:27:14.337829+00:00
-- url     : https://prove2.me/submissions/2bbe3588-ef12-4370-b16c-53657ff5c346

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open MeasureTheory Set Real Metric Complex Filter Topology
theorem _root_.solution {n : ℕ} {u v : Fin n → L2N} (hu : Orthonormal ℂ u)
    (hv : Orthonormal ℂ v) (ω : Fin n → ℂ) (hω : ∀ i, ‖ω i‖ ≤ 1) (p q : L2N) :
    ‖∑ i, ω i * (⟪u i, p⟫_ℂ * ⟪q, v i⟫_ℂ)‖ ≤ ‖p‖ * ‖q‖ := by
  have h1 : ‖∑ i, ω i * (⟪u i, p⟫_ℂ * ⟪q, v i⟫_ℂ)‖ ≤ ∑ i, ‖⟪u i, p⟫_ℂ‖ * ‖⟪v i, q⟫_ℂ‖ := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [norm_mul, norm_mul, ← inner_conj_symm (v i), Complex.norm_conj]
    exact mul_le_of_le_one_left (by positivity) (hω i)
  have hp := hu.sum_inner_products_le (s := Finset.univ) p
  have hq := hv.sum_inner_products_le (s := Finset.univ) q
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => ‖⟪u i, p⟫_ℂ‖)
    (fun i => ‖⟪v i, q⟫_ℂ‖)
  have h2 : ∑ i, ‖⟪u i, p⟫_ℂ‖ * ‖⟪v i, q⟫_ℂ‖ ≤ ‖p‖ * ‖q‖ := by
    have hnn : 0 ≤ ∑ i, ‖⟪u i, p⟫_ℂ‖ * ‖⟪v i, q⟫_ℂ‖ := by positivity
    have : (∑ i, ‖⟪u i, p⟫_ℂ‖ * ‖⟪v i, q⟫_ℂ‖) ^ 2 ≤ (‖p‖ * ‖q‖) ^ 2 := by
      rw [mul_pow]
      exact hcs.trans (mul_le_mul hp hq (by positivity) (by positivity))
    exact (pow_le_pow_iff_left₀ hnn (by positivity) two_ne_zero).1 this
  exact h1.trans h2
