-- Prove2me | solution 1 for SmoothAmbEq.Gaussian.posterior_gaussian_conjugacy
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T14:44:44.793274+00:00
-- url     : https://prove2.me/submissions/35b3deb8-729a-4613-812a-ada1c6546361

import Mathlib
import Definitions.hex_19.hex_27.Def_SmoothAmbEq_Gaussian_Model
import Definitions.hex_68.hex_91.Def_SmoothAmbEq_Gaussian_InsideSystem
import Definitions.hex_60.hex_fe.Def_SmoothAmbEq_Gaussian_Equilibrium

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

open SmoothAmbEq.Gaussian

/-- **Posterior of `Z` under the Gaussian prior** (Prop. A.1 + §5.1). -/
theorem solution (M : Model) {t : ℝ} (ht : 0 ≤ t) (y : ℝ) (f : ℝ → ℝ) :
    (∫ z, f z * Real.exp (z / M.σ ^ 2 * (y + 1 / 2 * M.σ ^ 2 * t) - z ^ 2 / (2 * M.σ ^ 2) * t)
        ∂(gaussianReal M.β₀ (M.σ₀ ^ 2).toNNReal)) /
      (∫ z, Real.exp (z / M.σ ^ 2 * (y + 1 / 2 * M.σ ^ 2 * t) - z ^ 2 / (2 * M.σ ^ 2) * t)
        ∂(gaussianReal M.β₀ (M.σ₀ ^ 2).toNNReal)) =
      ∫ z, f z ∂(posterior M t (M.ζ t * (y / M.σ ^ 2 + t / 2 + M.β₀ / M.σ₀ ^ 2))) := by
  have hσ := M.hσ; have hσ₀ := M.hσ₀
  set ζ := M.ζ t with hζdef
  have hζ : ζ = M.σ ^ 2 * M.σ₀ ^ 2 / (M.σ ^ 2 + t * M.σ₀ ^ 2) := rfl
  have hden : 0 < M.σ ^ 2 + t * M.σ₀ ^ 2 := by positivity
  have hζ0 : 0 < ζ := by rw [hζ]; positivity
  set m := ζ * (y / M.σ ^ 2 + t / 2 + M.β₀ / M.σ₀ ^ 2) with hm
  have hv0 : (M.σ₀ ^ 2).toNNReal ≠ 0 := by
    rw [Ne, Real.toNNReal_eq_zero, not_le]; positivity
  have hvζ : ζ.toNNReal ≠ 0 := by rw [Ne, Real.toNNReal_eq_zero, not_le]; exact hζ0
  set e : ℝ → ℝ := fun z =>
    Real.exp (z / M.σ ^ 2 * (y + 1 / 2 * M.σ ^ 2 * t) - z ^ 2 / (2 * M.σ ^ 2) * t) with he
  set K : ℝ := (Real.sqrt (2 * Real.pi * M.σ₀ ^ 2))⁻¹ / (Real.sqrt (2 * Real.pi * ζ))⁻¹ *
    Real.exp (m ^ 2 / (2 * ζ) - M.β₀ ^ 2 / (2 * M.σ₀ ^ 2)) with hK
  have hK0 : 0 < K := by
    rw [hK]
    have : 0 < Real.sqrt (2 * Real.pi * M.σ₀ ^ 2) := Real.sqrt_pos.2 (by positivity)
    have : 0 < Real.sqrt (2 * Real.pi * ζ) := Real.sqrt_pos.2 (by positivity)
    positivity
  -- the pointwise identity
  have hid : ∀ z, gaussianPDFReal M.β₀ (M.σ₀ ^ 2).toNNReal z * e z =
      K * gaussianPDFReal m ζ.toNNReal z := by
    intro z
    simp only [gaussianPDFReal, he, hK, Real.coe_toNNReal _ (sq_nonneg M.σ₀),
      Real.coe_toNNReal _ hζ0.le]
    have hs1 : 0 < Real.sqrt (2 * Real.pi * ζ) := Real.sqrt_pos.2 (by positivity)
    have hexp : -(z - M.β₀) ^ 2 / (2 * M.σ₀ ^ 2) +
        (z / M.σ ^ 2 * (y + 1 / 2 * M.σ ^ 2 * t) - z ^ 2 / (2 * M.σ ^ 2) * t) =
        (m ^ 2 / (2 * ζ) - M.β₀ ^ 2 / (2 * M.σ₀ ^ 2)) + -(z - m) ^ 2 / (2 * ζ) := by
      rw [hm, hζ]
      field_simp
      ring
    have : Real.exp (-(z - M.β₀) ^ 2 / (2 * M.σ₀ ^ 2)) *
        Real.exp (z / M.σ ^ 2 * (y + 1 / 2 * M.σ ^ 2 * t) - z ^ 2 / (2 * M.σ ^ 2) * t) =
        Real.exp (m ^ 2 / (2 * ζ) - M.β₀ ^ 2 / (2 * M.σ₀ ^ 2)) *
          Real.exp (-(z - m) ^ 2 / (2 * ζ)) := by
      rw [← Real.exp_add, ← Real.exp_add, hexp]
    rw [mul_assoc, this]
    have hs1' : Real.sqrt (2 * Real.pi * ζ) ≠ 0 := hs1.ne'
    field_simp
  have hnum : ∫ z, f z * e z ∂(gaussianReal M.β₀ (M.σ₀ ^ 2).toNNReal) =
      K * ∫ z, f z ∂(gaussianReal m ζ.toNNReal) := by
    rw [integral_gaussianReal_eq_integral_smul hv0, integral_gaussianReal_eq_integral_smul hvζ,
      ← integral_const_mul]
    congr 1; funext z
    simp only [smul_eq_mul]
    rw [show gaussianPDFReal M.β₀ (M.σ₀ ^ 2).toNNReal z * (f z * e z) =
      (gaussianPDFReal M.β₀ (M.σ₀ ^ 2).toNNReal z * e z) * f z by ring, hid]
    ring
  have hdenom : ∫ z, e z ∂(gaussianReal M.β₀ (M.σ₀ ^ 2).toNNReal) = K := by
    have := hnum
    have h1 : ∫ z, (fun _ => (1 : ℝ)) z * e z ∂(gaussianReal M.β₀ (M.σ₀ ^ 2).toNNReal) =
        K * ∫ z, (fun _ => (1 : ℝ)) z ∂(gaussianReal m ζ.toNNReal) := by
      rw [integral_gaussianReal_eq_integral_smul hv0, integral_gaussianReal_eq_integral_smul hvζ,
        ← integral_const_mul]
      congr 1; funext z
      simp only [smul_eq_mul]
      rw [show gaussianPDFReal M.β₀ (M.σ₀ ^ 2).toNNReal z * (1 * e z) =
        (gaussianPDFReal M.β₀ (M.σ₀ ^ 2).toNNReal z * e z) * 1 by ring, hid]
      ring
    simpa using h1
  show (∫ z, f z * e z ∂(gaussianReal M.β₀ (M.σ₀ ^ 2).toNNReal)) /
      (∫ z, e z ∂(gaussianReal M.β₀ (M.σ₀ ^ 2).toNNReal)) = ∫ z, f z ∂(gaussianReal m ζ.toNNReal)
  rw [hnum, hdenom]
  field_simp

