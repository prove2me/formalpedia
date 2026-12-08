-- Prove2me | solution 1 for LoeffenRenaud2010.Bridges.right_endpoint_discounted_cell_sandwich
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T15:48:13.940882+00:00
-- url     : https://prove2.me/submissions/aa710fe7-f46e-455e-9f12-9e9eb0e939a7

import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith

open MeasureTheory Set
open scoped ENNReal
set_option autoImplicit false

theorem solution (μ : Measure ℝ) (q a b h : ℝ) (hq : 0 ≤ q)
    (hab : a ≤ b) (hb : b-a ≤ h) :
    let V := ∫⁻ t in Ioc a b, ENNReal.ofReal (Real.exp (-q*t)) ∂μ
    let C := ENNReal.ofReal (Real.exp (-q*b)) * μ (Ioc a b)
    ENNReal.ofReal (Real.exp (-q*h))*V ≤ C ∧ C ≤ V := by
  dsimp only
  constructor
  · rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,← Measure.restrict_apply_univ,← lintegral_const]
    apply setLIntegral_mono' measurableSet_Ioc
    intro t ht
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _),← Real.exp_add]
    apply ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
    have h' : b ≤ h+t := by linarith [ht.1]
    linarith [mul_le_mul_of_nonneg_left h' hq]
  · rw [← Measure.restrict_apply_univ,← lintegral_const]
    apply setLIntegral_mono' measurableSet_Ioc
    intro t ht
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonpos_left ht.2 (neg_nonpos.mpr hq)))
