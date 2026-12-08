-- Prove2me | solution 1 for GlobalTheory.ChernReg.integrable_cutoff
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-08T17:48:42.446227+00:00
-- url     : https://prove2.me/submissions/6656f377-84bb-4993-a009-a1b4de61404c

import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option maxHeartbeats 800000

open MeasureTheory Set Metric

private theorem cutoff_representation (t : ℝ) :
    (if t < 1 then ((1 - t) ^ 2)⁻¹ * Real.exp (t - 1)⁻¹ else 0) =
      (Polynomial.X ^ 2 : Polynomial ℝ).eval (1 - t)⁻¹ * expNegInvGlue (1 - t) := by
  simp only [Polynomial.eval_pow, Polynomial.eval_X]
  by_cases ht : t < 1
  · have ht' : ¬1 - t ≤ 0 := by linarith
    simp only [if_pos ht, expNegInvGlue, if_neg ht', inv_pow]
    rw [show t - 1 = -(1 - t) by ring, inv_neg]
  · have ht' : 1 - t ≤ 0 := by linarith
    simp [ht, expNegInvGlue, ht']

private theorem cutoff_continuous :
    Continuous (fun t : ℝ =>
      if t < 1 then ((1 - t) ^ 2)⁻¹ * Real.exp (t - 1)⁻¹ else 0) := by
  convert (expNegInvGlue.continuous_polynomial_eval_inv_mul
    (Polynomial.X ^ 2 : Polynomial ℝ)).comp (continuous_const.sub continuous_id) using 1
  funext t
  exact cutoff_representation t

theorem solution {d : ℕ} {q : (Fin d → ℂ) → ℝ}
    (hc : Continuous q)
    (hh : ∀ (t : ℝ) ξ, q (t • ξ) = t ^ 2 * q ξ)
    (hp : ∀ ξ, ξ ≠ 0 → 0 < q ξ) :
    Integrable (fun ξ =>
      if q ξ < 1 then ((1 - q ξ) ^ 2)⁻¹ * Real.exp (q ξ - 1)⁻¹ else 0) := by
  have hpositive : ∀ ξ ∈ sphere (0 : Fin d → ℂ) 1, 0 < q ξ := by
    intro ξ hξ
    apply hp ξ
    intro hzero
    simpa [hzero] using hξ
  obtain ⟨c, hcpos, hclower⟩ :=
    (isCompact_sphere (0 : Fin d → ℂ) 1).exists_forall_le' hc.continuousOn hpositive
  apply (cutoff_continuous.comp hc).integrable_of_hasCompactSupport
  apply HasCompactSupport.intro (isCompact_closedBall (0 : Fin d → ℂ) (max 1 (1 / c)))
  intro ξ hξ
  have hr : max 1 (1 / c) < ‖ξ‖ := by
    simpa only [mem_closedBall, dist_zero_right, not_le] using hξ
  have hr1 : 1 < ‖ξ‖ := lt_of_le_of_lt (le_max_left _ _) hr
  have hr0 : ξ ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hr1)
  have hunit : NormedSpace.normalize ξ ∈ sphere (0 : Fin d → ℂ) 1 := by
    simpa only [mem_sphere, dist_zero_right] using NormedSpace.norm_normalize hr0
  have hmin := hclower (NormedSpace.normalize ξ) hunit
  have hhom := hh ‖ξ‖ (NormedSpace.normalize ξ)
  rw [NormedSpace.norm_smul_normalize] at hhom
  have hq : c * ‖ξ‖ ^ 2 ≤ q ξ := by
    calc
      c * ‖ξ‖ ^ 2 ≤ q (NormedSpace.normalize ξ) * ‖ξ‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hmin (sq_nonneg _)
      _ = q ξ := by simpa only [mul_comm] using hhom.symm
  have hcr : 1 < c * ‖ξ‖ := by
    have h := (div_lt_iff₀ hcpos).mp (lt_of_le_of_lt (le_max_right _ _) hr)
    simpa only [mul_comm] using h
  have hrr : ‖ξ‖ ≤ ‖ξ‖ ^ 2 := by nlinarith
  have hone : 1 < q ξ :=
    hcr.trans_le ((mul_le_mul_of_nonneg_left hrr hcpos.le).trans hq)
  exact if_neg (not_lt.mpr hone.le)

#print axioms solution
