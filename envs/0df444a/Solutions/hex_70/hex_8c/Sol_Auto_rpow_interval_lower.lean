-- Prove2me | solution 1 for Auto.rpow_interval_lower
-- status  : ACCEPTED   (prove)
-- author  : @DerDachDecker
-- created : 2026-11-30T01:40:37.257207+00:00
-- url     : https://prove2.me/submissions/63134b69-849e-496d-87c1-70324eaf08fa

import Mathlib
set_option autoImplicit false
open MeasureTheory Set Finset Real
open scoped BigOperators ENNReal NNReal
noncomputable section

theorem solution{p : ℝ} (hp : 1 < p) (m : ℕ) (hm : 1 ≤ m) :
    ((m + 1 : ℕ) : ℝ) ^ (-p) ≤
      ∫ x in (m : ℝ)..((m + 1 : ℕ) : ℝ), x ^ (-p) := by
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hlen : ((m + 1 : ℕ) : ℝ) - m = 1 := by push_cast; ring
  have hle : (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by push_cast; linarith
  calc ((m + 1 : ℕ) : ℝ) ^ (-p) = ∫ _ in (m : ℝ)..((m + 1 : ℕ) : ℝ), ((m + 1 : ℕ) : ℝ) ^ (-p) := by
        rw [intervalIntegral.integral_const, hlen, one_smul]
    _ ≤ ∫ x in (m : ℝ)..((m + 1 : ℕ) : ℝ), x ^ (-p) := by
        apply intervalIntegral.integral_mono_on hle intervalIntegrable_const
        · apply ContinuousOn.intervalIntegrable
          apply ContinuousOn.rpow_const continuousOn_id
          intro x hx
          rw [Set.uIcc_of_le hle] at hx
          exact Or.inl (ne_of_gt (by simp only [id]; linarith [hx.1]))
        · intro x hx
          exact Real.rpow_le_rpow_of_nonpos (by linarith [hx.1]) hx.2 (by linarith)
