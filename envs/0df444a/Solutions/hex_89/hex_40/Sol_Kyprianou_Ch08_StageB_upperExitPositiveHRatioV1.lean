-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.upperExitPositiveHRatioV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T13:43:35.002058+00:00
-- url     : https://prove2.me/submissions/f564fa09-5432-49bd-bcd5-1f10e31bde7e

import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A
import Theorems.hex_74.hex_07.Thm_Kyprianou_Ch08_StageB_cappedExitPayoffLimitV1
import Theorems.hex_d7.hex_5a.Thm_Kyprianou_Ch08_StageB_capRightContinuousMartingaleExpectationV1
import Mathlib.Probability.Martingale.Basic

open MeasureTheory ProbabilityTheory Filter Set Topology Kyprianou.Ch08
open scoped NNReal Topology
set_option autoImplicit false

theorem solution {Ω : Type} [m : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 m) (Y : ℝ≥0 → Ω → ℝ) (τ : Ω → WithTop ℝ≥0)
    (H : ℝ → ℝ) (q a y : ℝ) (hq : 0 < q) (hHa : H a ≠ 0)
    (hH : ∀ z ≤ a, 0 ≤ H z ∧ H z ≤ H a)
    (hτ : MeasureTheory.IsStoppingTime F τ)
    (hMart : Martingale (fun (t : ℝ≥0) w => Real.exp (-q*(t : ℝ))*H (Y t w)) F P)
    (hRight : ∀ᵐ w ∂P, ∀ t : ℝ≥0,
      ContinuousWithinAt (fun s : ℝ≥0 => Real.exp (-q*(s : ℝ))*H (Y s w)) (Ici t) t)
    (hInit : ∀ᵐ w ∂P, Y 0 w = y)
    (hPath : ∀ᵐ w ∂P,
      (∀ t : ℝ≥0, (t : WithTop ℝ≥0) < τ w → Y t w ≤ a) ∧
      (∀ t : ℝ≥0, τ w = (t : WithTop ℝ≥0) → Y t w = a)) :
    (∫ w, discountedAt q (τ w) ∂P) = H y / H a := by
  have hh := Kyprianou.Ch08.StageB.cappedExitPayoffLimitV1 P Y τ H q a y hq hH hPath
    (fun n => Kyprianou.Ch08.StageB.capRightContinuousMartingaleExpectationV1 P F Y τ H q a y hτ hMart hRight hInit n)
  rw [integral_mul_const] at hh
  exact (eq_div_iff hHa).mpr hh.symm
