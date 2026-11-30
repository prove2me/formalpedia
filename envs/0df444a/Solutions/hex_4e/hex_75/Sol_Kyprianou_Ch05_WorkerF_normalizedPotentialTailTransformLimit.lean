-- Prove2me | solution 1 for Kyprianou.Ch05.WorkerF.normalizedPotentialTailTransformLimit
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T16:20:00.017206+00:00
-- url     : https://prove2.me/submissions/832accc7-aa72-4701-b912-76959d085100

import Mathlib
import Theorems.hex_d3.hex_3d.Thm_Kyprianou_Ch05_WorkerF_tailRatioWeightLimit
import Theorems.hex_6b.hex_a0.Thm_Kyprianou_Ch05_WorkerF_shiftedExpTailIBP
import Definitions.hex_35.hex_dc.Def_Kyprianou_Ch05_TailRatioClassL
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
open Kyprianou.Ch05
set_option autoImplicit false


/-- Apply the integration-by-parts identity, pull the positive tail denominator out of the integral, and take the weighted ratio limit; at beta zero the quotient is one. -/
theorem solution
    (μ : Measure ℝ) (alpha beta : ℝ)
    (hL : IsTailRatioClassL μ alpha) (hb : 0 ≤ beta) :
    Tendsto (fun x : ℝ => (∫ z in Ioi x,
      Real.exp (-beta*(z-x)) ∂μ) / (μ (Ioi x)).toReal)
      atTop (nhds (if beta = 0 then 1 else alpha/(alpha+beta))) := by
  letI : IsFiniteMeasure μ := ⟨hL.2.2.1⟩
  by_cases hzero : beta = 0
  · subst beta
    simp only [neg_zero, zero_mul, Real.exp_zero, if_pos]
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    rw [integral_const, Measure.real, Measure.restrict_apply_univ, smul_eq_mul, mul_one]
    exact (div_self (ne_of_gt (hL.2.2.2.2.1 x hx))).symm
  · have hpos : 0 < beta := lt_of_le_of_ne hb (Ne.symm hzero)
    have h := Kyprianou.Ch05.WorkerF.tailRatioWeightLimit μ alpha beta hL hpos
    have hlim : Tendsto (fun x : ℝ => 1 - ∫ y in Ioi (0 : ℝ),
        beta * Real.exp (-beta*y) *
          ((μ (Ioi (x+y))).toReal / (μ (Ioi x)).toReal))
        atTop (nhds (1-beta/(alpha+beta))) := tendsto_const_nhds.sub h
    have heq : ∀ᶠ x : ℝ in atTop,
        1 - (∫ y in Ioi (0 : ℝ), beta * Real.exp (-beta*y) *
          ((μ (Ioi (x+y))).toReal / (μ (Ioi x)).toReal)) =
        (∫ z in Ioi x, Real.exp (-beta*(z-x)) ∂μ) / (μ (Ioi x)).toReal := by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
      have hHx := hL.2.2.2.2.1 x hx
      simp_rw [← mul_div_assoc]
      rw [integral_div, Kyprianou.Ch05.WorkerF.shiftedExpTailIBP μ x beta hpos]
      field_simp [ne_of_gt hHx] <;> ring
    have hsum : 0 < alpha+beta := by linarith [hL.1]
    have he : 1-beta/(alpha+beta) = alpha/(alpha+beta) := by
      field_simp [ne_of_gt hsum] <;> ring
    simpa [hzero, he] using hlim.congr' heq

