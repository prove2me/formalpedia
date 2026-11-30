-- Prove2me | solution 1 for LeastSquares.empiricalProcess_le_delta_norm
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:15:23.071976+00:00
-- url     : https://prove2.me/submissions/004b26d6-934c-472e-9da1-16033a447274

import Mathlib
import Definitions.hex_5b.hex_bd.Def_SLT_LeastSquares_Defs
import Definitions.hex_b1.hex_36.Def_SLT_LeastSquares_SubGaussianity
import Definitions.hex_cb.hex_11.Def_SLT_Dudley
import Definitions.hex_9d.hex_b4.Def_SLT_MetricEntropy
import Definitions.hex_93.hex_04.Def_SLT_GaussianMeasure
import Definitions.hex_6a.hex_79.Def_SLT_LeastSquares_DudleyApplication
import Theorems.hex_53.hex_f4.Thm_LeastSquares_euclideanNorm_nonneg
import Theorems.hex_d6.hex_ed.Thm_P2M_LeastSquares_inner_abs_le_norm_mul_norm__ec5cb7dbff1a
import Theorems.hex_c9.hex_85.Thm_IsSubGaussianProcess_symm
import Theorems.hex_b2.hex_be.Thm_LeastSquares_empiricalNorm_nonneg


set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory Metric GaussianMeasure
open LeastSquares
variable {X : Type*}
namespace LeastSquares
theorem _root_.solution (n : ℕ) (hn : 0 < n) (x : Fin n → X) (H : Set (X → ℝ))
    (δ : ℝ) (hδ : 0 < δ) (g : X → ℝ) (hg : g ∈ localizedBall H δ x) (w : Fin n → ℝ) :
    |(n : ℝ)⁻¹ * ∑ i, w i * g (x i)| ≤ δ / Real.sqrt n * euclideanNorm n w := by
  rw [abs_mul]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
  rw [abs_inv, abs_of_pos hn_pos]
  -- Define gx for cleaner notation
  let gx : Fin n → ℝ := fun i => g (x i)
  -- Cauchy-Schwarz: |∑ wᵢgᵢ| ≤ √(Σ wᵢ²) * √(Σ gᵢ²)
  have h_cs : |∑ i, w i * gx i| ≤ euclideanNorm n w * euclideanNorm n gx :=
    inner_abs_le_norm_mul_norm' n w gx
  -- euclideanNorm gx = √(Σ gᵢ²), and empiricalNorm = √(n⁻¹ Σ gᵢ²), so euclideanNorm = √n * empiricalNorm
  have h_norm_gx_sq : (euclideanNorm n gx)^2 = n * (empiricalNorm n gx)^2 := by
    unfold euclideanNorm empiricalNorm
    rw [sq_sqrt, sq_sqrt]
    · ring_nf
      rw [mul_inv_cancel₀ hn_ne, one_mul]
    · apply mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))
      exact Finset.sum_nonneg (fun i _ => sq_nonneg _)
    · exact Finset.sum_nonneg (fun i _ => sq_nonneg _)
  have h_norm_gx : euclideanNorm n gx ≤ Real.sqrt n * δ := by
    have h_sq : (euclideanNorm n gx)^2 ≤ n * δ^2 := by
      rw [h_norm_gx_sq]
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg n)
      -- empiricalNorm n gx ≤ δ means empiricalNorm^2 ≤ δ^2 since both are non-negative
      have h1 : empiricalNorm n gx ≤ δ := hg.2
      have h2 : 0 ≤ empiricalNorm n gx := empiricalNorm_nonneg n gx
      exact sq_le_sq' (by linarith) h1
    have h_sqrt : euclideanNorm n gx ≤ Real.sqrt (n * δ^2) := by
      rw [← Real.sqrt_sq (euclideanNorm_nonneg _ _)]
      exact Real.sqrt_le_sqrt h_sq
    rw [Real.sqrt_mul (Nat.cast_nonneg n), Real.sqrt_sq (le_of_lt hδ)] at h_sqrt
    exact h_sqrt
  calc (n : ℝ)⁻¹ * |∑ i, w i * g (x i)|
      = (n : ℝ)⁻¹ * |∑ i, w i * gx i| := rfl
    _ ≤ (n : ℝ)⁻¹ * (euclideanNorm n w * euclideanNorm n gx) := by
        apply mul_le_mul_of_nonneg_left h_cs (inv_nonneg.mpr (Nat.cast_nonneg n))
    _ ≤ (n : ℝ)⁻¹ * (euclideanNorm n w * (Real.sqrt n * δ)) := by
        apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (Nat.cast_nonneg n))
        apply mul_le_mul_of_nonneg_left h_norm_gx (euclideanNorm_nonneg _ _)
    _ = δ / Real.sqrt n * euclideanNorm n w := by
        have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
        have hsqrt_ne : Real.sqrt n ≠ 0 := ne_of_gt hsqrt_pos
        -- n⁻¹ * (euclideanNorm * (√n * δ)) = δ / √n * euclideanNorm
        -- = n⁻¹ * √n * δ * euclideanNorm = (√n / n) * δ * euclideanNorm
        -- = (1 / √n) * δ * euclideanNorm = δ / √n * euclideanNorm
        calc (↑n)⁻¹ * (euclideanNorm n w * (√↑n * δ))
            = (↑n)⁻¹ * √↑n * δ * euclideanNorm n w := by ring
          _ = (√↑n)⁻¹ * δ * euclideanNorm n w := by
              -- n⁻¹ * √n = (√n * √n)⁻¹ * √n = (√n)⁻¹ * (√n)⁻¹ * √n = (√n)⁻¹
              have h : (↑n)⁻¹ * √↑n = (√↑n)⁻¹ := by
                have hn_eq : (↑n : ℝ) = √↑n * √↑n := (Real.mul_self_sqrt (Nat.cast_nonneg n)).symm
                rw [hn_eq]
                field_simp
                rw [Real.sqrt_sq (Real.sqrt_nonneg _)]
              rw [h]
          _ = δ / √↑n * euclideanNorm n w := by rw [div_eq_mul_inv, mul_comm δ]
end LeastSquares
