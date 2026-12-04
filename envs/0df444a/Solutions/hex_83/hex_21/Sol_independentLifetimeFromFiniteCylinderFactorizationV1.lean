-- Prove2me | solution 1 for independentLifetimeFromFiniteCylinderFactorizationV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T16:08:25.327162+00:00
-- url     : https://prove2.me/submissions/b7df610f-ffec-4c69-aa3d-1c29c166f01e

import Mathlib
import Theorems.hex_3a.hex_89.Thm_Kyprianou_Ch06_WorkerC_jointKilledCylinderMeasureExt
open ProbabilityTheory MeasureTheory Set
set_option autoImplicit false

theorem solution
    {Ω T S I : Type} [MeasurableSpace Ω] [MeasurableSpace T] [MeasurableSpace S]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (D : Ω → T) (Y : I → Ω → S)
    (hD : Measurable D) (hY : ∀ t, Measurable (Y t))
    (h : ∀ (k : ℕ) (times : Fin k → I) (A : Fin k → Set S) (B : Set T),
      (∀ i, MeasurableSet (A i)) → MeasurableSet B →
      P {w | D w ∈ B ∧ ∀ i, Y (times i) w ∈ A i} =
        P {w | D w ∈ B} * P {w | ∀ i, Y (times i) w ∈ A i}) :
    IndepFun D (fun w t => Y t w) P := by
  have hYm : Measurable (fun w t => Y t w) := measurable_pi_lambda _ hY
  apply (indepFun_iff_map_prod_eq_prod_map_map hD.aemeasurable hYm.aemeasurable).2
  haveI : IsProbabilityMeasure (P.map D) := Measure.isProbabilityMeasure_map hD.aemeasurable
  haveI : IsProbabilityMeasure (P.map (fun w t => Y t w)) := Measure.isProbabilityMeasure_map hYm.aemeasurable
  haveI : IsProbabilityMeasure (P.map (fun w => (D w,fun t => Y t w))) :=
    Measure.isProbabilityMeasure_map (hD.prodMk hYm).aemeasurable
  apply Kyprianou.Ch06.WorkerC.jointKilledCylinderMeasureExt
  intro k times A B hA hB
  let C : Set (I → S) := {f | ∀ i, f (times i) ∈ A i}
  have hc : MeasurableSet C := by
    rw [show C = ⋂ i, (fun f : I → S => f (times i)) ⁻¹' A i from by ext f; simp [C]]
    exact MeasurableSet.iInter fun i => measurable_pi_apply _ (hA i)
  change (P.map (fun w => (D w,fun t => Y t w))) (B ×ˢ C) =
    ((P.map D).prod (P.map (fun w t => Y t w))) (B ×ˢ C)
  rw [Measure.map_apply (hD.prodMk hYm) (hB.prod hc),Measure.prod_prod,
    Measure.map_apply hD hB,Measure.map_apply hYm hc]
  exact h k times A B hA hB

