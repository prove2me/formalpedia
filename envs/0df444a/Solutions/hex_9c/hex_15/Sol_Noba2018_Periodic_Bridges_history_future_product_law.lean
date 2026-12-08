-- Prove2me | solution 1 for Noba2018.Periodic.Bridges.history_future_product_law
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T18:23:51.658488+00:00
-- url     : https://prove2.me/submissions/241f4097-a64e-44cc-ac12-853f272c67c2

import Mathlib.MeasureTheory.Measure.Prod
open MeasureTheory Set
open scoped ENNReal
set_option autoImplicit false

theorem solution {Ω H E : Type*} [MeasurableSpace Ω] [MeasurableSpace H] [MeasurableSpace E]
    (P : Measure Ω) [IsFiniteMeasure P] (ν : Measure E) [IsFiniteMeasure ν]
    (h : Ω → H) (Y : Ω → E) (hh : Measurable h) (hmY : Measurable Y)
    (hRegen : ∀ B : Set H, MeasurableSet B →
      (P.restrict (h ⁻¹' B)).map Y = P (h ⁻¹' B) • ν) :
    P.map (fun w => (h w,Y w)) = (P.map h).prod ν := by
  letI : IsFiniteMeasure (P.map h) := Measure.isFiniteMeasure_map _ _
  letI : IsFiniteMeasure (P.map (fun w => (h w,Y w))) := Measure.isFiniteMeasure_map _ _
  apply Measure.ext_prod
  intro B C hB hC
  rw [Measure.map_apply (hh.prodMk hmY) (hB.prod hC),Measure.prod_prod,
    Measure.map_apply hh hB]
  change P (h ⁻¹' B ∩ Y ⁻¹' C) = _
  have H := congrArg (fun Q : Measure E => Q C) (hRegen B hB)
  rw [Measure.map_apply hmY hC, Measure.restrict_apply (hmY hC),
    Measure.smul_apply, smul_eq_mul] at H
  rwa [inter_comm]
