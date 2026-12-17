-- Prove2me | solution 1 for Young.Hybrid.norm_gammaFac_le
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T17:10:59.822051+00:00
-- url     : https://prove2.me/submissions/a5a014eb-0987-482c-9aa7-d09349857372

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_eb.hex_58.Def_Young_Hybrid_GammaFactor
import Definitions.hex_62.hex_ba.Def_Young_Hybrid_GammaRatio
import Theorems.hex_99.hex_6f.Thm_Young_Hybrid_Gamma_quot_le
import Theorems.hex_b6.hex_cf.Thm_Young_Hybrid_norm_gammaFac
import Theorems.hex_a3.hex_dc.Thm_Young_Hybrid_peetre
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

/-- **Size of the gamma factor** for `0 < σ₀ ≤ σ ≤ 1/2`:
`|γ_s(r)| ≤ C (1 + |y|) (1 + |r|)^{2σ - 1}`. -/
theorem solution {σ₀ : ℝ} (hσ₀ : 0 < σ₀) (hσ₀2 : σ₀ ≤ 1 / 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ σ y r : ℝ, σ₀ ≤ σ → σ ≤ 1 / 2 →
      ‖gammaFac (σ + y * Complex.I) r‖ ≤ C * (1 + |y|) * (1 + |r|) ^ (2 * σ - 1) := by
  set K := 1 / (2 * (σ₀ / 2)) + (1 / (σ₀ / 2) ^ 3 + 1 / (σ₀ / 2) ^ 2) / 3 +
      Real.log (1 / 2 + 1) + Real.log (2 / (σ₀ / 2)) with hK
  refine ⟨Real.pi * Real.exp K ^ 2 * 2, by positivity, fun σ y r hσ₀σ hσ ↦ ?_⟩
  rw [norm_gammaFac]
  have q1 := Gamma_quot_le hσ₀ hσ₀σ hσ ((y + r) / 2)
  have q2 := Gamma_quot_le hσ₀ hσ₀σ hσ ((y - r) / 2)
  simp only at q1 q2
  rw [← hK] at q1 q2
  set e := 1 / 2 - σ with he
  have he0 : 0 ≤ e := by linarith
  have he1 : e ≤ 1 / 2 := by linarith
  have p1 := peetre (y := y) (r := r) he0 (y + r) (Or.inl rfl)
  have p2 := peetre (y := y) (r := r) he0 (y - r) (Or.inr rfl)
  have hs : σ - 1 / 2 = -e := by rw [he]; ring
  rw [hs] at q1 q2
  have hπ : Real.pi ^ (1 - 2 * σ) ≤ Real.pi := by
    rw [show (1 - 2 * σ) = 2 * e by rw [he]; ring]
    calc Real.pi ^ (2 * e) ≤ Real.pi ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith [Real.pi_gt_three]) (by linarith)
      _ = Real.pi := Real.rpow_one _
  have hy : (2 : ℝ) ^ e * (1 + |y|) ^ e * (2 ^ e * (1 + |y|) ^ e) ≤ 2 * (1 + |y|) := by
    have h2 : (2 : ℝ) ^ e * 2 ^ e ≤ 2 := by
      rw [← Real.rpow_add (by norm_num)]
      calc (2 : ℝ) ^ (e + e) ≤ 2 ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        _ = 2 := Real.rpow_one 2
    have hy2 : (1 + |y|) ^ e * (1 + |y|) ^ e ≤ 1 + |y| := by
      rw [← Real.rpow_add (by positivity)]
      calc (1 + |y|) ^ (e + e) ≤ (1 + |y|) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg y]) (by linarith)
        _ = 1 + |y| := Real.rpow_one _
    calc _ = (2 ^ e * 2 ^ e) * ((1 + |y|) ^ e * (1 + |y|) ^ e) := by ring
      _ ≤ 2 * (1 + |y|) := mul_le_mul h2 hy2 (by positivity) (by norm_num)
  have hr : (1 + |r|) ^ (-e) * (1 + |r|) ^ (-e) = (1 + |r|) ^ (2 * σ - 1) := by
    rw [← Real.rpow_add (by positivity)]; congr 1; rw [he]; ring
  have hq1 : ‖Complex.Gamma ((σ / 2 : ℝ) + ((y + r) / 2 : ℝ) * Complex.I)‖ /
      ‖Complex.Gamma (((1 - σ) / 2 : ℝ) + ((y + r) / 2 : ℝ) * Complex.I)‖ ≤
      Real.exp K * (2 ^ e * (1 + |y|) ^ e * (1 + |r|) ^ (-e)) :=
    q1.trans (mul_le_mul_of_nonneg_left p1 (by positivity))
  have hq2 : ‖Complex.Gamma ((σ / 2 : ℝ) + ((y - r) / 2 : ℝ) * Complex.I)‖ /
      ‖Complex.Gamma (((1 - σ) / 2 : ℝ) + ((y - r) / 2 : ℝ) * Complex.I)‖ ≤
      Real.exp K * (2 ^ e * (1 + |y|) ^ e * (1 + |r|) ^ (-e)) :=
    q2.trans (mul_le_mul_of_nonneg_left p2 (by positivity))
  calc _ ≤ Real.pi * (Real.exp K * (2 ^ e * (1 + |y|) ^ e * (1 + |r|) ^ (-e))) *
        (Real.exp K * (2 ^ e * (1 + |y|) ^ e * (1 + |r|) ^ (-e))) := by
        gcongr
    _ = Real.pi * Real.exp K ^ 2 * ((2 ^ e * (1 + |y|) ^ e * (2 ^ e * (1 + |y|) ^ e)) *
        ((1 + |r|) ^ (-e) * (1 + |r|) ^ (-e))) := by ring
    _ ≤ Real.pi * Real.exp K ^ 2 * ((2 * (1 + |y|)) * ((1 + |r|) ^ (-e) * (1 + |r|) ^ (-e))) := by
        gcongr
    _ = Real.pi * Real.exp K ^ 2 * 2 * (1 + |y|) * (1 + |r|) ^ (2 * σ - 1) := by rw [hr]; ring
