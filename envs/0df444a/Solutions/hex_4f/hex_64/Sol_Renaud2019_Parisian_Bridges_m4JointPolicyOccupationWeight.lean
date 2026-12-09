-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.m4JointPolicyOccupationWeight
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T03:08:26.103028+00:00
-- url     : https://prove2.me/submissions/aff67efd-9858-479e-8213-81f421b99a95

import Definitions.hex_52.hex_ce.Def_Renaud2019_Parisian_Model
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Renaud2019.Parisian
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

/-- The occupation weight is jointly measurable for a merely jointly
measurable reserve process. This supports Fatou on sample × dividend
level without relying on right-continuity of the pre-payment reserve. -/
theorem solution {Ω : Type*} [MeasurableSpace Ω] (U : ℝ≥0 → Ω → ℝ)
    (hU : Measurable (Function.uncurry U)) (p q : ℝ) :
    Measurable (fun z : ℝ≥0 × Ω => ENNReal.ofReal
      (Real.exp (-q*(z.1:ℝ)-p*(negativeOccupation U z.1 z.2).toReal))) := by
  let A : Set ((ℝ≥0 × Ω) × ℝ) := {y | 0 < y.2 ∧ y.2 ≤ (y.1.1:ℝ) ∧ U y.2.toNNReal y.1.2 < 0}
  have hU' : Measurable (fun y : (ℝ≥0 × Ω) × ℝ => U y.2.toNNReal y.1.2) :=
    hU.comp ((measurable_real_toNNReal.comp measurable_snd).prodMk measurable_fst.snd)
  have hA : MeasurableSet A := (measurableSet_lt measurable_const measurable_snd).inter
    ((measurableSet_le measurable_snd (NNReal.continuous_coe.measurable.comp measurable_fst.fst)).inter
    (measurableSet_lt hU' measurable_const))
  have hO : Measurable (fun z : ℝ≥0 × Ω => negativeOccupation U z.1 z.2) := by
    change Measurable (fun z : ℝ≥0 × Ω => volume (Prod.mk z ⁻¹' A))
    exact measurable_measure_prodMk_left hA
  exact (((NNReal.continuous_coe.measurable.comp measurable_fst).const_mul (-q)).sub
    (hO.ennreal_toReal.const_mul p)).exp.ennreal_ofReal
