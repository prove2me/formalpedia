-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.exponentialJointFrullaniQuotientV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T20:36:01.664751+00:00
-- url     : https://prove2.me/submissions/e277000d-fde4-40f8-b86b-55650b0950cd

import Theorems.hex_d7.hex_bb.Thm_Kyprianou_Ch01_frullani_complex
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic
open MeasureTheory Set
set_option autoImplicit false
/-- Exponential of the unrestricted joint Frullani integral. -/
theorem solution (p : Real) (z : Complex) (hp : 0 < p) (hz : z.re ≤ 0) :
    Complex.exp (∫ r in Ioi (0 : Real),
      (Complex.exp (z * (r : Complex)) - 1) *
        Complex.exp (-(p : Complex) * (r : Complex)) / (r : Complex)) =
      (p : Complex) / ((p : Complex) - z) := by
  obtain ⟨_,h⟩ := Kyprianou.Ch01.frullani_complex p 1 z hp zero_lt_one hz
  have hpC : (p : Complex) ≠ 0 := by exact_mod_cast hp.ne'
  have hden : (p : Complex) - z ≠ 0 := by
    intro hzero
    have hre := congrArg Complex.re hzero
    simp only [Complex.sub_re,Complex.ofReal_re,Complex.zero_re] at hre
    linarith
  have harg : 1-z/(p : Complex) ≠ 0 := by
    have he : 1-z/(p : Complex) = ((p : Complex)-z)/(p : Complex) := by
      field_simp
    rw [he]
    exact div_ne_zero hden hpC
  have hlog : Complex.exp (-Complex.log (1-z/(p : Complex))) =
      (p : Complex)/((p : Complex)-z) := by
    rw [Complex.exp_neg,Complex.exp_log harg]
    field_simp
  have hint : (∫ r in Ioi (0 : Real),
      (Complex.exp (z*(r : Complex))-1)*Complex.exp (-(p : Complex)*(r : Complex))/(r : Complex)) =
      -(∫ r in Ioi (0 : Real), (1-Complex.exp (z*(r : Complex))) *
        ((1 : Complex)*Complex.exp (-(p : Complex)*(r : Complex))/(r : Complex))) := by
    rw [← integral_neg]
    apply integral_congr_ae
    filter_upwards [] with r
    ring
  rw [hint]
  simp only [Complex.ofReal_one,neg_mul,one_mul] at h
  simpa only [one_mul,neg_mul] using h.symm.trans hlog
