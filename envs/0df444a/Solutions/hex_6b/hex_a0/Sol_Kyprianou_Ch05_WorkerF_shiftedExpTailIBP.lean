-- Prove2me | solution 1 for Kyprianou.Ch05.WorkerF.shiftedExpTailIBP
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T16:19:15.754548+00:00
-- url     : https://prove2.me/submissions/9e582196-fefc-4cd1-80d5-738ecb2bc87c

import Mathlib
import Theorems.hex_48.hex_62.Thm_Kyprianou_Ch05_WorkerF_shiftedExpComplementReal
import Definitions.hex_35.hex_dc.Def_Kyprianou_Ch05_TailRatioClassL
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
open Kyprianou.Ch05
set_option autoImplicit false


/-- Subtract the complement integral from the constant integral using bounded exponential integrability. -/
theorem solution
    (μ : Measure ℝ) [IsFiniteMeasure μ] (x beta : ℝ) (hb : 0 < beta) :
    (∫ z in Ioi x, Real.exp (-beta*(z-x)) ∂μ) =
      (μ (Ioi x)).toReal - ∫ y in Ioi (0 : ℝ),
        beta * Real.exp (-beta*y) * (μ (Ioi (x+y))).toReal := by
  have hm : AEStronglyMeasurable (fun z => Real.exp (-beta*(z-x)))
      (μ.restrict (Ioi x)) := by fun_prop
  have hi := Integrable.of_bound hm 1 (by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr hb.le) (sub_nonneg.mpr (mem_Ioi.mp hz).le)))
  have h := Kyprianou.Ch05.WorkerF.shiftedExpComplementReal μ x beta hb
  rw [integral_sub (integrable_const (1 : ℝ)) hi, integral_const,
    Measure.real, Measure.restrict_apply_univ, smul_eq_mul, mul_one] at h
  linarith

