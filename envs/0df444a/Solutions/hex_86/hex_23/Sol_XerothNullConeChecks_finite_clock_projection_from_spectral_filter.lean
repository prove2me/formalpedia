-- Prove2me | solution 1 for XerothNullConeChecks.finite_clock_projection_from_spectral_filter
-- status  : ACCEPTED   (prove)
-- author  : @Xeroth
-- created : 2026-11-28T23:48:50.771947+00:00
-- url     : https://prove2.me/submissions/4c7295d8-eb9a-4330-8129-2307698d9661

import Mathlib

open MeasureTheory Set

theorem solution {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (R : H →L[ℂ] H) (contraction : ∀ x, ‖R x‖ ≤ ‖x‖) (Ω ψ : H)
    (μ : Measure ℝ) [IsFiniteMeasure μ] (total : μ.real univ ≤ 1)
    (L ℓ : ℝ) (hL : 0 < L) (hℓ : 0 < ℓ)
    (tail : ‖R ψ‖ ^ 2 = ∫ u in Ioi ℓ, (L / (L + u)) ^ 2 ∂μ) :
    ‖R Ω‖ ≤ ‖Ω - ψ‖ + (1 / 2 : ℝ) * Real.sqrt (L / ℓ) := by
  have hconst : 0 ≤ L / (4 * ℓ) := by positivity
  have scalar (u : ℝ) (hu : ℓ < u) : (L / (L + u)) ^ 2 ≤ L / (4 * ℓ) := by
    have hden : 0 < L + u := by linarith
    field_simp [hden.ne', hℓ.ne']
    nlinarith [mul_nonneg hL.le (sq_nonneg (L - u)), mul_nonneg (sq_nonneg L) (sub_nonneg.mpr hu.le)]
  have hf := norm_setIntegral_le_of_norm_le_const (μ := μ) (s := Ioi ℓ)
    (f := fun u : ℝ => (L / (L + u)) ^ 2) (measure_lt_top μ _)
    (C := L / (4 * ℓ)) (fun u hu => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (L / (L + u)))]
      exact scalar u hu)
  have hmass : μ.real (Ioi ℓ) ≤ 1 := (measureReal_mono (subset_univ _)).trans total
  have htail : ‖R ψ‖ ^ 2 ≤ L / (4 * ℓ) := by
    rw [tail]
    exact (le_abs_self _).trans (hf.trans ((mul_le_mul_of_nonneg_left hmass hconst).trans_eq (mul_one _)))
  have hs : ‖R ψ‖ ≤ (1 / 2 : ℝ) * Real.sqrt (L / ℓ) := by
    have hscale : L / (4 * ℓ) = (L / ℓ) / 4 := by ring
    rw [hscale] at htail
    nlinarith [Real.sq_sqrt (show 0 ≤ L / ℓ by positivity), Real.sqrt_nonneg (L / ℓ), norm_nonneg (R ψ)]
  calc ‖R Ω‖ = ‖R (Ω - ψ) + R ψ‖ := by rw [← R.map_add, sub_add_cancel]
    _ ≤ ‖R (Ω - ψ)‖ + ‖R ψ‖ := norm_add_le _ _
    _ ≤ _ := add_le_add (contraction _) hs
#print axioms solution
