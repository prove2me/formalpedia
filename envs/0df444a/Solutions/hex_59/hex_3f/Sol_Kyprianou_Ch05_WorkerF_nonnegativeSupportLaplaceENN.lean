-- Prove2me | solution 1 for Kyprianou.Ch05.WorkerF.nonnegativeSupportLaplaceENN
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T00:38:40.417559+00:00
-- url     : https://prove2.me/submissions/f7f2398c-fdd7-4f1e-9362-9de2377a0de5

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false

/-- On nonnegative support the exponential is bounded by one, hence integrable for a finite measure; convert its integral to a nonnegative integral. -/
theorem solution
    (μ : Measure ℝ) [IsFiniteMeasure μ] (b : ℝ) (hb : 0 ≤ b)
    (hs : μ (Iio 0) = 0) :
    (∫⁻ z, ENNReal.ofReal (Real.exp (-b*z)) ∂μ) =
      ENNReal.ofReal (∫ z, Real.exp (-b*z) ∂μ) := by
  have hae : ∀ᵐ z ∂μ, 0 ≤ z := by
    rw [ae_iff]
    simpa [not_le, Iio] using hs
  have hi : Integrable (fun z : ℝ => Real.exp (-b*z)) μ := by
    apply Integrable.of_bound (by fun_prop) 1
    filter_upwards [hae] with z hz
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hb) hz)
  exact (ofReal_integral_eq_lintegral_ofReal hi
    (Eventually.of_forall fun _ => (Real.exp_pos _).le)).symm
