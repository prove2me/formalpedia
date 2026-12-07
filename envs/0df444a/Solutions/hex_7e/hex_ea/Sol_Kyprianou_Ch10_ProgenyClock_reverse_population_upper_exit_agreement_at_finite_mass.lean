-- Prove2me | solution 1 for Kyprianou.Ch10.ProgenyClock.reverse_population_upper_exit_agreement_at_finite_mass
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T17:53:21.612312+00:00
-- url     : https://prove2.me/submissions/42ed0649-b7d1-4db1-9ceb-1c943219fd00

import Theorems.hex_4b.hex_7c.Thm_Kyprianou_Ch10_ProgenyClock_stopped_progeny_equals_occupation_at_finite_time
import Theorems.hex_22.hex_fc.Thm_Kyprianou_Ch10_SupremumRepair_stopped_progeny_finite_at_finite_strict_upcross
import Theorems.hex_c6.hex_f4.Thm_Kyprianou_Ch10_ProgenyClock_finite_mass_and_clock_on_short_right_window
import Theorems.hex_b3.hex_5c.Thm_Kyprianou_Ch10_LampertiRepair_finite_occupation_clock_continuous_before_integrability_horizon
import Theorems.hex_c4.hex_44.Thm_Kyprianou_Ch10_ProgenyClock_finite_upper_observations_approach_finite_upcross
import Theorems.hex_31.hex_5c.Thm_Kyprianou_Ch10_ProgenyClock_reverse_first_high_time_eq_population_exit_clock
import Definitions.hex_55.hex_12.Def_Kyprianou_Ch10_ProgenyExitRepairV3

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
open Kyprianou.Ch10.StageD (upcross)
open Kyprianou.Ch10.Bridges (stoppedProgenyV3)
theorem solution
    {Ω : Type*} [MeasurableSpace Ω] (Y : CSBPRaw Ω) (w : Ω) (a τ : Time)
    (hStart : Y.process 0 w ≤ (a : Mass))
    (hτ : upcross Y a w = (τ : Mass))
    (hPath : Measurable (fun z : ℝ => Y.process z.toNNReal w))
    (hRight : ∀ t : Time, ContinuousWithinAt (fun s => Y.process s w) (Ici t) t)
    (hFiniteMass : Y.process τ w < ⊤) :
    sInf ((fun u : Time => (u : Mass)) '' {u : Time |
      ∃ v : ℝ, lampertiReverse Y w u = some v ∧ (a : ℝ) < v}) =
      stoppedProgenyV3 Y w (upcross Y a w) := by
  have hA : Clock.occupation Y.process w τ < ⊤ := by
    rw [← Kyprianou.Ch10.ProgenyClock.stopped_progeny_equals_occupation_at_finite_time Y w τ, ← hτ]
    exact Kyprianou.Ch10.SupremumRepair.stopped_progeny_finite_at_finite_strict_upcross Y w a (hτ.symm ▸ ENNReal.coe_lt_top)
  obtain ⟨b,hb,hbA,hbMass⟩ :=
    Kyprianou.Ch10.ProgenyClock.finite_mass_and_clock_on_short_right_window Y w τ (hRight τ) hFiniteMass hA
  have hCont : ContinuousWithinAt (Clock.occupation Y.process w) (Ici τ) τ :=
    (Kyprianou.Ch10.LampertiRepair.finite_occupation_clock_continuous_before_integrability_horizon
      (fun z : ℝ => Y.process z.toNNReal w) hPath τ b hb hbA.ne).continuousWithinAt
  have hApprox := Kyprianou.Ch10.ProgenyClock.finite_upper_observations_approach_finite_upcross
    Y w a τ b hStart hτ hb hbA hbMass
  exact Kyprianou.Ch10.ProgenyClock.reverse_first_high_time_eq_population_exit_clock
    Y w a τ hStart hτ hPath hRight hCont hApprox

