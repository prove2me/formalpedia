-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.joint_measurability_of_independent_splice_path
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T09:52:02.712262+00:00
-- url     : https://prove2.me/submissions/0f80eb83-879a-416e-b057-0e285d1b52a2

import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

open MeasureTheory Set
open scoped ENNReal NNReal
set_option autoImplicit false

theorem solution {Ω ξ β : Type} [MeasurableSpace Ω] [MeasurableSpace ξ] [MeasurableSpace β]
    (H : ℝ≥0 × Ω → β) (D : ℝ≥0 × ξ → β) (L : Ω → ℝ≥0∞)
    (hH : Measurable H) (hD : Measurable D) (hL : Measurable L) :
    Measurable (fun v : ℝ≥0 × (Ω × ξ) =>
      if L v.2.1 < (v.1 : ℝ≥0∞) then D (v.1 - (L v.2.1).toNNReal,v.2.2)
      else H (v.1,v.2.1)) := by
  have hw : Measurable (fun v : ℝ≥0 × (Ω × ξ) => v.2.1) :=
    measurable_fst.comp measurable_snd
  have hz : Measurable (fun v : ℝ≥0 × (Ω × ξ) => v.2.2) :=
    measurable_snd.comp measurable_snd
  have ht : Measurable (fun v : ℝ≥0 × (Ω × ξ) => v.1) := measurable_fst
  have hC : MeasurableSet {v : ℝ≥0 × (Ω × ξ) | L v.2.1 < (v.1 : ℝ≥0∞)} :=
    measurableSet_lt (hL.comp hw) (ENNReal.continuous_coe.measurable.comp ht)
  have hc : Measurable (fun v : ℝ≥0 × (Ω × ξ) => v.1 - (L v.2.1).toNNReal) := by
    change Measurable (fun v : ℝ≥0 × (Ω × ξ) =>
      Real.toNNReal ((v.1 : ℝ) - ((L v.2.1).toNNReal : ℝ)))
    exact measurable_real_toNNReal.comp
      ((NNReal.continuous_coe.measurable.comp ht).sub
        (NNReal.continuous_coe.measurable.comp (hL.comp hw).ennreal_toNNReal))
  exact (hD.comp (hc.prodMk hz)).piecewise hC (hH.comp (ht.prodMk hw))
