-- Prove2me | solution 1 for Kyprianou.Ch05.bivariateCrossingIndicatorMeasurableV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T17:00:17.861132+00:00
-- url     : https://prove2.me/submissions/161eadff-5be0-4cd9-b032-daed2d2ac669

import Mathlib
import Theorems.hex_a3.hex_31.Thm_Kyprianou_Ch05_predictableTimeCoordinateV1
import Definitions.hex_de.hex_e2.Def_Kyprianou_Ch05_BivariateKilledSubordinator
open MeasureTheory ProbabilityTheory Filter Set Topology Kyprianou.Ch05
open scoped NNReal ENNReal Classical
set_option autoImplicit false

theorem solution
    (x : ℝ) (T S B A : Set ℝ)
    (hT : MeasurableSet T) (hS : MeasurableSet S)
    (hB : MeasurableSet B) (hA : MeasurableSet A) :
    Measurable (fun p : (ℝ × ℝ) × (ℝ × ℝ) =>
      if p.2.1 ∈ T ∧ p.1.1 ∈ S ∧ x-p.1.2 ∈ B ∧
        p.1.2+p.2.2-x ∈ A ∧ p.1.2 ≤ x ∧ x < p.1.2+p.2.2
      then (1 : ENNReal) else 0) := by
  classical
  have hp1 : Measurable (fun p : (ℝ × ℝ) × (ℝ × ℝ) => p.1.1) :=
    measurable_fst.comp measurable_fst
  have hp2 : Measurable (fun p : (ℝ × ℝ) × (ℝ × ℝ) => p.1.2) :=
    measurable_snd.comp measurable_fst
  have hj1 : Measurable (fun p : (ℝ × ℝ) × (ℝ × ℝ) => p.2.1) :=
    measurable_fst.comp measurable_snd
  have hj2 : Measurable (fun p : (ℝ × ℝ) × (ℝ × ℝ) => p.2.2) :=
    measurable_snd.comp measurable_snd
  exact Measurable.ite ((hT.preimage hj1).inter ((hS.preimage hp1).inter
    ((hB.preimage (hp2.const_sub x)).inter ((hA.preimage ((hp2.add hj2).sub_const x)).inter
      ((measurableSet_le hp2 measurable_const).inter
        (measurableSet_lt measurable_const (hp2.add hj2)))))))
    measurable_const measurable_const

