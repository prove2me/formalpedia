-- Prove2me | solution 1 for Young.Hybrid.lgw_inversion
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:41:37.182842+00:00
-- url     : https://prove2.me/submissions/76e41918-7512-45c0-aeba-e0e824f7b540

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_9d.hex_4e.Def_Young_Hybrid_GaussWeight
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Theorems.hex_ff.hex_0d.Thm_Young_Hybrid_integral_kernel_exp
import Mathlib

/-!
# The Gaussian-log weight and its Mellin inversion (Theorem 1.5, stage A3)

`w(x) = c·exp(-(log x)²)` with `c = exp((log 2)²)`, so `w ≥ 1` on `[1/2, 1]` (`one_le_lgw`).
Its Mellin transform is `w̃(s) = c√π·exp(s²/4)`, with `|w̃(σ + it)| = c√π·exp((σ² - t²)/4)`
(`norm_gwM`), and Mellin inversion holds on every vertical line (`lgw_inversion`):
`w(y) = (1/2π) ∫ w̃(σ + it) y^{-(σ + it)} dt` for `y > 0`. The proof is a Gaussian integral
(`integral_kernel_exp`) after `y = e^v`. Summing over `n` with `Σ |a_n| n^{-σ} < ∞` gives
`Σ a_n w(n/X) = (1/2π) ∫ w̃(σ + it) X^{σ + it} Σ a_n n^{-(σ + it)} dt` (`lgw_sum_inversion`).
-/

open Complex MeasureTheory

namespace Young.Hybrid

























end Young.Hybrid



open Complex MeasureTheory
open Young
open Young.Hybrid

/-- **Mellin inversion for the Gaussian-log weight**: for `y > 0` and every `σ`,
`w(y) = (1/2π) ∫ w̃(σ + it) y^{-(σ + it)} dt`. -/
theorem solution {y : ℝ} (hy : 0 < y) (σ : ℝ) :
    (lgw y : ℂ) = 1 / (2 * Real.pi) * ∫ t : ℝ, gwM (σ + t * I) * (y : ℂ) ^ (-(σ + t * I)) := by
  set v := Real.log y
  set T := 2 * Real.sqrt Real.pi with hTdef
  have hT : 0 < T := by positivity
  have hπT : Real.pi / T ^ 2 = 1 / 4 := by
    rw [hTdef, mul_pow, Real.sq_sqrt Real.pi_pos.le]; field_simp; ring
  set u := σ / 2 - v
  set K : ℂ := gwC * Real.sqrt Real.pi * cexp ((σ ^ 2 / 4 - σ * v : ℝ))
  have hpt : ∀ t : ℝ, gwM (σ + t * I) * (y : ℂ) ^ (-(σ + t * I)) =
      K * cexp (-((Real.pi / T ^ 2 : ℝ) : ℂ) * t ^ 2 + (u * I) * t + 0) := by
    intro t
    have hy0 : (y : ℂ) ≠ 0 := ofReal_ne_zero.mpr hy.ne'
    rw [cpow_def_of_ne_zero hy0, ← ofReal_log hy.le, hπT]
    simp only [gwM, K]
    rw [mul_assoc, mul_assoc (_ * _) (cexp _), ← Complex.exp_add, ← Complex.exp_add]
    congr 2
    simp only [u, v]
    push_cast
    ring_nf
    rw [I_sq]
    ring
  simp_rw [hpt]
  rw [integral_const_mul, integral_kernel_exp hT u]
  have hu : ((T ^ 2 * u ^ 2 / (4 * Real.pi) : ℝ) : ℂ) = ((u ^ 2 : ℝ) : ℂ) := by
    congr 1; rw [hTdef, mul_pow, Real.sq_sqrt Real.pi_pos.le]; field_simp; ring
  rw [hu]
  simp only [lgw, K, u, v]
  have hs : (Real.sqrt Real.pi : ℂ) * (Real.sqrt Real.pi : ℂ) = Real.pi := by
    rw [← ofReal_mul, Real.mul_self_sqrt Real.pi_pos.le]
  have hπ : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [hTdef]
  push_cast
  have e : cexp ((σ : ℂ) ^ 2 / 4 - σ * (Real.log y : ℂ)) *
      cexp (-((σ : ℂ) / 2 - (Real.log y : ℂ)) ^ 2) = cexp (-((Real.log y : ℂ) ^ 2)) := by
    rw [← Complex.exp_add]; congr 1; ring
  calc (gwC : ℂ) * cexp (-((Real.log y : ℂ) ^ 2))
      = 1 / (2 * Real.pi) * ((gwC : ℂ) * ((Real.sqrt Real.pi : ℂ) * (Real.sqrt Real.pi : ℂ)) * 2 *
          (cexp ((σ : ℂ) ^ 2 / 4 - σ * (Real.log y : ℂ)) *
            cexp (-((σ : ℂ) / 2 - (Real.log y : ℂ)) ^ 2))) := by
        rw [hs, e]; field_simp
    _ = _ := by ring
