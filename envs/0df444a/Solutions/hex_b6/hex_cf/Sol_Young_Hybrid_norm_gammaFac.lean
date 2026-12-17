-- Prove2me | solution 1 for Young.Hybrid.norm_gammaFac
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:35:47.230027+00:00
-- url     : https://prove2.me/submissions/39071092-4c77-4e63-83f8-3d5ea0297b03

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_eb.hex_58.Def_Young_Hybrid_GammaFactor
import Definitions.hex_62.hex_ba.Def_Young_Hybrid_GammaRatio
import Mathlib

/-!
# The gamma factor `γ_s(r)` of Young's (4.4) (Theorem 1.5, stage A1)

* `norm_deriv_digamma_sub_inv_le`: `|ψ'(z) - 1/z| ≤ C_δ/|z|²` for `Re z ≥ δ`, by the Cauchy
  estimate applied to `ψ(z) - log z + 1/(2z)`.
-/

open Filter Topology MeasureTheory Set Metric

namespace Young.Hybrid














/-! ### The gamma factor and its size -/



theorem norm_Gammaℝ (x t : ℝ) :
    ‖Complex.Gammaℝ (x + t * Complex.I)‖ =
      Real.pi ^ (-x / 2) * ‖Complex.Gamma ((x / 2 : ℝ) + (t / 2 : ℝ) * Complex.I)‖ := by
  rw [Complex.Gammaℝ_def, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos]
  congr 2
  · simp
  · congr 1; push_cast; ring

theorem norm_Gamma_conj' (x t : ℝ) :
    ‖Complex.Gamma (x + ((-t : ℝ) : ℂ) * Complex.I)‖ = ‖Complex.Gamma (x + t * Complex.I)‖ := by
  have : ((x : ℂ) + ((-t : ℝ) : ℂ) * Complex.I) = (starRingEnd ℂ) (x + t * Complex.I) := by
    apply Complex.ext <;> simp
  rw [this, Complex.Gamma_conj, Complex.norm_conj]









end Young.Hybrid



open Filter Topology MeasureTheory Set Metric
open Young
open Young.Hybrid

/-- `|γ_s(r)|` in terms of four values of `Γ` on vertical lines. -/
theorem solution (σ y r : ℝ) :
    ‖gammaFac (σ + y * Complex.I) r‖ = Real.pi ^ (1 - 2 * σ) *
      (‖Complex.Gamma ((σ / 2 : ℝ) + ((y + r) / 2 : ℝ) * Complex.I)‖ /
        ‖Complex.Gamma (((1 - σ) / 2 : ℝ) + ((y + r) / 2 : ℝ) * Complex.I)‖) *
      (‖Complex.Gamma ((σ / 2 : ℝ) + ((y - r) / 2 : ℝ) * Complex.I)‖ /
        ‖Complex.Gamma (((1 - σ) / 2 : ℝ) + ((y - r) / 2 : ℝ) * Complex.I)‖) := by
  unfold gammaFac
  have e1 : (σ : ℂ) + y * Complex.I + r * Complex.I = (σ : ℂ) + ((y + r : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  have e2 : (σ : ℂ) + y * Complex.I - r * Complex.I = (σ : ℂ) + ((y - r : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  have e3 : 1 - ((σ : ℂ) + y * Complex.I) + r * Complex.I =
      ((1 - σ : ℝ) : ℂ) + ((-(y - r) : ℝ) : ℂ) * Complex.I := by push_cast; ring
  have e4 : 1 - ((σ : ℂ) + y * Complex.I) - r * Complex.I =
      ((1 - σ : ℝ) : ℂ) + ((-(y + r) : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [e1, e2, e3, e4, norm_div, norm_mul, norm_mul, norm_Gammaℝ, norm_Gammaℝ, norm_Gammaℝ,
    norm_Gammaℝ]
  have c3 : ((-(y - r) : ℝ) / 2 : ℝ) = -((y - r) / 2) := by ring
  have c4 : ((-(y + r) : ℝ) / 2 : ℝ) = -((y + r) / 2) := by ring
  rw [c3, c4, norm_Gamma_conj', norm_Gamma_conj']
  have hπ : Real.pi ^ (1 - 2 * σ) =
      (Real.pi ^ (-σ / 2) * Real.pi ^ (-σ / 2)) / (Real.pi ^ (-(1 - σ) / 2) *
        Real.pi ^ (-(1 - σ) / 2)) := by
    rw [← Real.rpow_add Real.pi_pos, ← Real.rpow_add Real.pi_pos, ← Real.rpow_sub Real.pi_pos]
    congr 1; ring
  rw [hπ]
  field_simp
