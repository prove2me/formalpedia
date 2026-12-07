-- Prove2me | solution 1 for Kyprianou.Ch10.Bridges.critical_conditioned_initial_mass
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T20:47:50.516395+00:00
-- url     : https://prove2.me/submissions/3cf3ff3a-7379-4fe4-8f8c-8f2335f72f7a

import Definitions.hex_58.hex_e9.Def_Kyprianou_Ch10_Core03
import Theorems.hex_5a.hex_3a.Thm_Kyprianou_Ch10_Grey_population_natural_past
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

open MeasureTheory Set
open scoped NNReal ENNReal
open Kyprianou.Ch10
open Kyprianou.Ch10.StageDConditioning (IsPopulationConditioning populationDensity)
set_option autoImplicit false

theorem solution
    {Ω : Type*} [MeasurableSpace Ω] (Y : CSBPRaw Ω) (x : Time)
    (C : Conditioning.CandidateLaw Ω) (hC : IsPopulationConditioning Y 0 x C) :
    ∀ᵐ w ∂C.tilted, Y.process 0 w = (x : Mass) := by
  letI := Y.probability x
  let A := {w | Y.process 0 w = (x : Mass)}
  have hcoord := (Kyprianou.Ch10.Grey.population_natural_past Y).2.2 0 1 zero_le_one
  have hA : @MeasurableSet Ω (naturalPast Y 1) A := hcoord (measurableSet_singleton _)
  have hCaf : @MeasurableSet Ω (C.filtration 1) Aᶜ := by
    rw [hC.2.1 1]
    exact hA.compl
  have hm : MeasurableSet A := Y.measurable_coordinate 0 (measurableSet_singleton _)
  have hn : Y.law x Aᶜ = 0 := by rw [measure_compl hm (measure_ne_top _ _), Y.starts_at x]; simp
  rw [ae_iff]
  change C.tilted Aᶜ = 0
  rw [hC.2.2 1 Aᶜ zero_lt_one hCaf]
  simp [Measure.restrict_eq_zero.mpr hn]
