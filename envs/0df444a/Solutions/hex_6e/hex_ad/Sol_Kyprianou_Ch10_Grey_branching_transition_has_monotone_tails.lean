-- Prove2me | solution 1 for Kyprianou.Ch10.Grey.branching_transition_has_monotone_tails
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T11:55:34.820783+00:00
-- url     : https://prove2.me/submissions/167fbd33-6157-4f24-841d-7015461a726a

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10

theorem solution {Ω : Type} [MeasurableSpace Ω] (Y : CSBPRaw Ω)
    (hY : HasBranching Y) (t : Time) (b : Mass) :
    Monotone (fun x : Time => transition Y t x (Ioi b)) := by
  intro x y hxy
  let z := y-x
  have hy : x+z = y := add_tsub_cancel_of_le hxy
  let A := Y.process t ⁻¹' Ioi b
  have hA : MeasurableSet A := Y.measurable_coordinate t measurableSet_Ioi
  have hS : Measurable (fun p : Ω × Ω => Y.process t p.1 + Y.process t p.2) :=
    ((Y.measurable_coordinate t).comp measurable_fst).add ((Y.measurable_coordinate t).comp measurable_snd)
  have hsub : A ×ˢ (univ : Set Ω) ⊆ (fun p : Ω × Ω => Y.process t p.1 + Y.process t p.2) ⁻¹' Ioi b := by
    intro p hp
    exact (show b < Y.process t p.1 from hp.1).trans_le le_self_add
  change transition Y t x (Ioi b) ≤ transition Y t y (Ioi b)
  rw [← hy,hY t x z,Measure.map_apply hS measurableSet_Ioi,
    transition,Measure.map_apply (Y.measurable_coordinate t) measurableSet_Ioi]
  have H := measure_mono (μ := (Y.law x).prod (Y.law z)) hsub
  letI := Y.probability z
  rw [Measure.prod_prod,measure_univ,mul_one] at H
  exact H
