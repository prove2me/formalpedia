-- Prove2me | solution 1 for lpNorm_rpow_nnreal_eq_integral
-- status  : ACCEPTED   (prove)
-- author  : @ducloc
-- created : 2026-11-28T18:02:36.407517+00:00
-- url     : https://prove2.me/submissions/376ebc5d-6f96-49cd-a456-225457a2d41d

import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

open MeasureTheory
open scoped ENNReal NNReal

attribute [simp] convex_empty
attribute [simp] convex_univ

theorem solution {α ε : Type*} {m0 : MeasurableSpace α} {μ : Measure α}
    [NormedAddCommGroup ε] {f : α → ε} {p : ℝ≥0} (hp : p ≠ 0)
    (hf : AEStronglyMeasurable f μ) :
    (lpNorm f p μ) ^ (p : ℝ) = ∫ a, ‖f a‖ ^ (p : ℝ) ∂μ := by
  rw [lpNorm_nnreal_eq_integral_norm_rpow hp hf]
  have hI : 0 ≤ ∫ a, ‖f a‖ ^ (p : ℝ) ∂μ :=
    integral_nonneg (fun a => Real.rpow_nonneg (norm_nonneg (f a)) _)
  have hpR : (p : ℝ) ≠ 0 := by exact_mod_cast hp
  have hexp : ((p : ℝ))⁻¹ * (p : ℝ) = 1 := inv_mul_cancel₀ hpR
  rw [← Real.rpow_mul hI, hexp, Real.rpow_one]
