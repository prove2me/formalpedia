-- Prove2me | solution 1 for LeastSquares.dist_euclidean_eq_sqrt_n_mul_dist_empirical
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:56:01.549974+00:00
-- url     : https://prove2.me/submissions/c322cc37-2c56-40a9-98b9-82f8ee287cc0

import Definitions.hex_22.hex_be.Def_SLT_LeastSquares_LinearRegression_LocalizedBall
import Definitions.hex_6a.hex_4e.Def_SLT_LeastSquares_LinearRegression_EuclideanReduction

set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory Metric Set
open scoped NNReal ENNReal
open LeastSquares
variable {n d : ℕ}
namespace LeastSquares
theorem _root_.solution (hn : 0 < n)
    (v₁ v₂ : EmpiricalSpace n) :
    dist (empiricalToEuclidean n v₁) (empiricalToEuclidean n v₂) =
    Real.sqrt n * dist v₁ v₂ := by
  -- Distance in EmpiricalSpace is empiricalNorm (v₁ - v₂)
  show ‖empiricalToEuclidean n v₁ - empiricalToEuclidean n v₂‖ =
       Real.sqrt n * empiricalNorm n (v₁ - v₂)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn_nonneg : (0 : ℝ) ≤ n := le_of_lt hn_pos
  have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
  -- LHS: √(Σᵢ (v₁ i - v₂ i)²), RHS: √n * √(n⁻¹ * Σᵢ (v₁ i - v₂ i)²)
  rw [EuclideanSpace.norm_eq]
  unfold empiricalNorm
  -- The sums are the same
  have hsum_eq : ∑ i : Fin n, ‖(empiricalToEuclidean n v₁ - empiricalToEuclidean n v₂) i‖ ^ 2 =
      ∑ i : Fin n, ((v₁ - v₂) i) ^ 2 := by
    apply Finset.sum_congr rfl
    intro i _
    have h1 : (empiricalToEuclidean n v₁ - empiricalToEuclidean n v₂) i = v₁ i - v₂ i := rfl
    have h2 : (v₁ - v₂) i = v₁ i - v₂ i := rfl
    rw [h1, h2, Real.norm_eq_abs, sq_abs]
  rw [hsum_eq]
  -- √(S) = √n * √(n⁻¹ * S) when n > 0
  set S := ∑ i : Fin n, ((v₁ - v₂) i) ^ 2
  calc Real.sqrt S = Real.sqrt (n * ((n : ℝ)⁻¹ * S)) := by rw [mul_inv_cancel_left₀ hn_ne S]
    _ = Real.sqrt n * Real.sqrt ((n : ℝ)⁻¹ * S) := Real.sqrt_mul hn_nonneg _
end LeastSquares
