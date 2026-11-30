-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.randomLevelInverseClockAEMeasurableV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T11:16:18.397637+00:00
-- url     : https://prove2.me/submissions/08fcc805-b727-48b9-84da-db235dbac21b

import Theorems.hex_bd.hex_48.Thm_Kyprianou_Ch06_Bridges_inverseClockDenseTimeRepresentationV2
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
open MeasureTheory Filter Set Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false

/-- The strict inverse at a measurable random clock level is almost surely
measurable for a coordinate-measurable almost surely increasing clock. -/
theorem solution {Omega : Type} [MeasurableSpace Omega] (P : Measure Omega)
    (L : NNReal → Omega → NNReal) (s : Omega → NNReal)
    (hL : ∀ t, Measurable (L t)) (hs : AEMeasurable s P)
    (hm : ∀ᵐ w ∂P, Monotone (fun t => L t w)) :
    AEMeasurable (fun w => excursionInverseClockV2 L (s w) w) P := by
  classical
  let q := TopologicalSpace.denseSeq NNReal
  let D := range q
  have hD : Dense D := TopologicalSpace.denseRange_denseSeq NNReal
  letI : Countable D := (Set.countable_range q).to_subtype
  let S := hs.mk s
  have hS : Measurable S := hs.measurable_mk
  have hM : Measurable (fun w =>
      ⨅ t : D, if S w < L t.val w then (t.val : WithTop NNReal) else ⊤) :=
    Measurable.iInf (fun t =>
      Measurable.ite (measurableSet_lt hS (hL t.val)) measurable_const measurable_const)
  apply hM.aemeasurable.congr
  filter_upwards [hm, hs.ae_eq_mk] with w hw hsw
  change s w = S w at hsw
  rw [← hsw]
  exact (Bridges.inverseClockDenseTimeRepresentationV2 L w (s w) D hD hw).symm
