-- Prove2me | solution 1 for Young.Hybrid.Gamma_quot_le
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T17:06:05.457793+00:00
-- url     : https://prove2.me/submissions/3abd08e3-4ca2-44da-a70b-738dd6b78be0

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_eb.hex_58.Def_Young_Hybrid_GammaFactor
import Definitions.hex_62.hex_ba.Def_Young_Hybrid_GammaRatio
import Theorems.hex_07.hex_5a.Thm_Young_Hybrid_norm_Gamma_ratio_bounds
import Mathlib

/-!
# The gamma factor `γ_s(r)` of Young's (4.4) (Theorem 1.5, stage A1)

* `norm_deriv_digamma_sub_inv_le`: `|ψ'(z) - 1/z| ≤ C_δ/|z|²` for `Re z ≥ δ`, by the Cauchy
  estimate applied to `ψ(z) - log z + 1/(2z)`.
-/

open Filter Topology MeasureTheory Set Metric

namespace Young.Hybrid














/-! ### The gamma factor and its size -/















end Young.Hybrid



open Filter Topology MeasureTheory Set Metric
open Young
open Young.Hybrid

/-- For `0 < σ₀ ≤ σ ≤ 1/2`, `|Γ(σ/2 + ib)| / |Γ((1-σ)/2 + ib)| ≤ e^{K} (1 + |b|)^{σ - 1/2}`. -/
theorem solution {σ₀ σ : ℝ} (hσ₀ : 0 < σ₀) (hσ₀σ : σ₀ ≤ σ) (hσ : σ ≤ 1 / 2) (b : ℝ) :
    let K := 1 / (2 * (σ₀ / 2)) + (1 / (σ₀ / 2) ^ 3 + 1 / (σ₀ / 2) ^ 2) / 3 +
      Real.log (1 / 2 + 1) + Real.log (2 / (σ₀ / 2))
    ‖Complex.Gamma ((σ / 2 : ℝ) + b * Complex.I)‖ /
        ‖Complex.Gamma (((1 - σ) / 2 : ℝ) + b * Complex.I)‖ ≤
      Real.exp K * (1 + |b|) ^ (σ - 1 / 2) := by
  intro K
  have hσ₀1 : σ₀ / 2 ≤ 1 := by linarith
  obtain ⟨hlo, -⟩ := norm_Gamma_ratio_bounds (δ := σ₀ / 2) (A := 1 / 2) (by positivity) hσ₀1
    (a := (1 - σ) / 2) (a' := σ / 2) (b := b) (by linarith) (by linarith) (by linarith)
  have hpos : 0 < ‖Complex.Gamma (((1 - σ) / 2 : ℝ) + b * Complex.I)‖ := by
    refine norm_pos_iff.mpr (Complex.Gamma_ne_zero_of_re_pos ?_)
    simp; linarith
  rw [div_le_iff₀ hpos]
  have hd : (1 - σ) / 2 - σ / 2 = 1 / 2 - σ := by ring
  rw [hd] at hlo
  have hK0 : 0 ≤ K := by
    have h1 : 0 ≤ Real.log (1 / 2 + 1) := Real.log_nonneg (by norm_num)
    have h2 : 0 ≤ Real.log (2 / (σ₀ / 2)) := Real.log_nonneg (by
      rw [le_div_iff₀ (by positivity)]; linarith)
    positivity
  have hb1 : (1 : ℝ) ≤ 1 + |b| := by linarith [abs_nonneg b]
  -- `‖Γ(σ/2+ib)‖ ≤ ‖Γ((1-σ)/2+ib)‖ e^{K(1/2-σ)} (1+|b|)^{σ-1/2}`
  have hG := norm_nonneg (Complex.Gamma ((σ / 2 : ℝ) + b * Complex.I))
  have key : ‖Complex.Gamma ((σ / 2 : ℝ) + b * Complex.I)‖ ≤
      ‖Complex.Gamma (((1 - σ) / 2 : ℝ) + b * Complex.I)‖ *
        (Real.exp (K * (1 / 2 - σ)) * (1 + |b|) ^ (σ - 1 / 2)) := by
    have hprod : Real.exp (-(K * (1 / 2 - σ))) * (1 + |b|) ^ (1 / 2 - σ) *
        (Real.exp (K * (1 / 2 - σ)) * (1 + |b|) ^ (σ - 1 / 2)) = 1 := by
      have : Real.exp (-(K * (1 / 2 - σ))) * Real.exp (K * (1 / 2 - σ)) = 1 := by
        rw [← Real.exp_add]; simp
      have h2 : (1 + |b|) ^ (1 / 2 - σ) * (1 + |b|) ^ (σ - 1 / 2) = 1 := by
        rw [← Real.rpow_add (by linarith)]; simp
      calc _ = (Real.exp (-(K * (1 / 2 - σ))) * Real.exp (K * (1 / 2 - σ))) *
            ((1 + |b|) ^ (1 / 2 - σ) * (1 + |b|) ^ (σ - 1 / 2)) := by ring
        _ = 1 := by rw [this, h2, one_mul]
    have hX : 0 ≤ Real.exp (K * (1 / 2 - σ)) * (1 + |b|) ^ (σ - 1 / 2) := by positivity
    calc ‖Complex.Gamma ((σ / 2 : ℝ) + b * Complex.I)‖
        = ‖Complex.Gamma ((σ / 2 : ℝ) + b * Complex.I)‖ *
            (Real.exp (-(K * (1 / 2 - σ))) * (1 + |b|) ^ (1 / 2 - σ)) *
            (Real.exp (K * (1 / 2 - σ)) * (1 + |b|) ^ (σ - 1 / 2)) := by
          rw [mul_assoc, hprod, mul_one]
      _ ≤ _ := mul_le_mul_of_nonneg_right hlo hX
  refine key.trans ?_
  rw [mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ hpos.le
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (by positivity)
  nlinarith
