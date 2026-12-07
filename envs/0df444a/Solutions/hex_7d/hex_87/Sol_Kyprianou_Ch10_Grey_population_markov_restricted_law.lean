-- Prove2me | solution 1 for Kyprianou.Ch10.Grey.population_markov_restricted_law
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T11:59:43.834967+00:00
-- url     : https://prove2.me/submissions/44cf506d-4b90-446d-adc0-d0bc8c25038f

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Theorems.hex_53.hex_fd.Thm_Kyprianou_Ch10_Grey_actual_population_transition_kernel
import Mathlib.MeasureTheory.Measure.GiryMonad

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10

theorem solution {Ω : Type} [MeasurableSpace Ω] (Y : CSBPRaw Ω)
    (hY : HasBranching Y) (hM : HasPathMarkov Y) (x s t : Time) (A : Set Ω)
    (hA : MeasurableSet[naturalPast Y s] A) :
    ((Y.law x).restrict A).map (Y.process (s+t)) =
      (((Y.law x).restrict A).map (Y.process s)).bind (extendedTransition Y t) := by
  let P := Y.law x
  have hK := Kyprianou.Ch10.Grey.actual_population_transition_kernel Y hY t
  ext B hB
  have hKb : Measurable (fun a : Mass => extendedTransition Y t a B) := (Measure.measurable_coe hB).comp hK
  change ((P.restrict A).map (Y.process (s+t))) B =
    ((P.restrict A).map (Y.process s)).bind (extendedTransition Y t) B
  rw [Measure.map_apply (Y.measurable_coordinate _) hB,
    Measure.restrict_apply (Y.measurable_coordinate _ hB),
    Measure.bind_apply hB hK.aemeasurable,
    lintegral_map hKb (Y.measurable_coordinate s)]
  rw [inter_comm]
  exact hM s t x A B hA hB
