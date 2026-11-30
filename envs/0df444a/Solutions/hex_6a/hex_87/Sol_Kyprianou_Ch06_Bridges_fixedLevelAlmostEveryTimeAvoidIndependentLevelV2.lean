-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.fixedLevelAlmostEveryTimeAvoidIndependentLevelV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T22:18:11.040876+00:00
-- url     : https://prove2.me/submissions/2aa9dfaf-c9da-4b49-85fe-9a01475f1f08

import Mathlib
open MeasureTheory Set Filter
open scoped NNReal ENNReal
set_option autoImplicit false

/-- Fixed-level almost-everywhere atomlessness implies almost-everywhere
avoidance of a level drawn independently from any finite law. -/
theorem solution {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (Y : Real → Omega → Real)
    (hY : Measurable (fun z : Real × Omega => Y z.1 z.2))
    (nu : Measure Real) [IsFiniteMeasure nu]
    (h : ∀ x : Real, ∀ᵐ r ∂(volume.restrict (Ioi (0 : Real))),
      P {w | Y r w = x} = 0) :
    ∀ᵐ r ∂(volume.restrict (Ioi (0 : Real))),
      (P.prod nu) {z : Omega × Real | Y r z.1 = z.2} = 0 := by
  let V := (volume : Measure Real).restrict (Ioi 0)
  let A : Set (Real × (Omega × Real)) := {z | Y z.1 z.2.1 = z.2.2}
  let B : Set (Real × (Real × Omega)) := {z | Y z.2.1 z.2.2 = z.1}
  have hA : MeasurableSet A := measurableSet_eq_fun
    (hY.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd)))
    (measurable_snd.comp measurable_snd)
  have hB : MeasurableSet B := measurableSet_eq_fun (hY.comp measurable_snd) measurable_fst
  have hB0 : (nu.prod (V.prod P)) B = 0 := by
    rw [Measure.prod_apply hB]
    apply lintegral_eq_zero_of_ae_eq_zero
    filter_upwards [] with x
    change (V.prod P) {z : Real × Omega | Y z.1 z.2 = x} = 0
    rw [Measure.prod_apply (measurableSet_eq_fun hY measurable_const)]
    exact lintegral_eq_zero_of_ae_eq_zero (h x)
  let ass : (Real × Omega) × Real ≃ᵐ Real × (Omega × Real) :=
    MeasurableEquiv.prodAssoc
  let sw : (Real × Omega) × Real ≃ᵐ Real × (Real × Omega) :=
    MeasurableEquiv.prodComm
  let rot := ass.symm.trans sw
  have hrot : Measure.map rot (V.prod (P.prod nu)) = nu.prod (V.prod P) := by
    change Measure.map (sw ∘ ass.symm) _ = _
    rw [← Measure.map_map sw.measurable ass.symm.measurable]
    have h1 : Measure.map ass.symm (V.prod (P.prod nu)) = (V.prod P).prod nu :=
      ((measurePreserving_prodAssoc V P nu).symm).map_eq
    rw [h1]
    exact Measure.prod_swap
  have hA0 : (V.prod (P.prod nu)) A = 0 := by
    rw [← hrot,Measure.map_apply rot.measurable hB] at hB0
    exact hB0
  rw [Measure.prod_apply hA] at hA0
  exact (lintegral_eq_zero_iff' (measurable_measure_prodMk_left hA).aemeasurable).mp hA0
