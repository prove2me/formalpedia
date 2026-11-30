-- Prove2me | solution 1 for Kyprianou.Ch05.WorkerF.shiftedExpComplementReal
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T16:18:48.306046+00:00
-- url     : https://prove2.me/submissions/6bd87133-9e26-4b0f-9e75-a3fd55b0a012

import Mathlib
import Theorems.hex_dc.hex_79.Thm_Kyprianou_Ch05_WorkerF_finiteTailAntitone
import Theorems.hex_18.hex_7d.Thm_Kyprianou_Ch05_WorkerF_shiftedExpComplementENN
import Definitions.hex_35.hex_dc.Def_Kyprianou_Ch05_TailRatioClassL
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
open Kyprianou.Ch05
set_option autoImplicit false


/-- Convert the nonnegative layer-cake equality to real integrals, using finite measure tails. -/
theorem solution
    (μ : Measure ℝ) [IsFiniteMeasure μ] (x beta : ℝ) (hb : 0 < beta) :
    (∫ z in Ioi x, (1-Real.exp (-beta*(z-x))) ∂μ) =
      ∫ y in Ioi (0 : ℝ),
        beta * Real.exp (-beta*y) * (μ (Ioi (x+y))).toReal := by
  have ha : 0 ≤ᵐ[μ.restrict (Ioi x)] (fun z => 1-Real.exp (-beta*(z-x))) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
    apply sub_nonneg.mpr
    exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr hb.le) (sub_nonneg.mpr (mem_Ioi.mp hz).le))
  have hma : AEStronglyMeasurable (fun z => 1-Real.exp (-beta*(z-x)))
      (μ.restrict (Ioi x)) := by fun_prop
  have hm := (Kyprianou.Ch05.WorkerF.finiteTailAntitone μ).measurable
  have hmb : AEStronglyMeasurable
      (fun y => beta * Real.exp (-beta*y) * (μ (Ioi (x+y))).toReal)
      (volume.restrict (Ioi (0 : ℝ))) := by
    exact (((measurable_const.mul (Real.continuous_exp.measurable.comp
      (measurable_const.mul measurable_id))).mul
      (hm.comp (measurable_const.add measurable_id)))).aestronglyMeasurable
  have hb' : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))]
      (fun y => beta * Real.exp (-beta*y) * (μ (Ioi (x+y))).toReal) :=
    Eventually.of_forall fun y => by positivity
  rw [integral_eq_lintegral_of_nonneg_ae ha hma,
    integral_eq_lintegral_of_nonneg_ae hb' hmb,
    Kyprianou.Ch05.WorkerF.shiftedExpComplementENN μ x beta hb]
  congr 1
  apply lintegral_congr
  intro y
  rw [ENNReal.ofReal_mul (by positivity : 0 ≤ beta * Real.exp (-beta*y)),
    ENNReal.ofReal_toReal (measure_ne_top μ _), mul_comm]

