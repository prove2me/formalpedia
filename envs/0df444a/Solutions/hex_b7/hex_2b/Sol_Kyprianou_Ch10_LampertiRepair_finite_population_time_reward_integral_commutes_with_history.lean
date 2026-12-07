-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.finite_population_time_reward_integral_commutes_with_history
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T06:54:16.412777+00:00
-- url     : https://prove2.me/submissions/aa4bffca-f193-466e-90b3-7291a7e9c9cb

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
set_option autoImplicit false

theorem solution
    {Ω : Type} [MeasurableSpace Ω] (Y : CSBPRaw Ω)
    (x : Time) (A : Set Ω)
    (H : ℝ × Ω → Mass) (hH : Measurable H)
    (hVersion : ∀ᵐ w ∂Y.law x, ∀ s : ℝ, H (s,w) = Y.process s.toNNReal w)
    (G : Mass → ℝ) (hG : Measurable G) (C : ℝ) (hC : ∀ z, ‖G z‖ ≤ C)
    (a b : ℝ) (hab : a ≤ b) :
    (∫ t in a..b, ∫ w in A, G (Y.process t.toNNReal w) ∂Y.law x) =
    ∫ w in A, (∫ t in a..b, G (H (t,w))) ∂Y.law x := by

  let P := (Y.law x).restrict A
  let I := volume.restrict (Ioc a b)
  letI : IsProbabilityMeasure (Y.law x) := Y.probability x
  letI : IsFiniteMeasure P := by dsimp [P]; infer_instance
  letI : IsFiniteMeasure I := ⟨by simpa [I] using (measure_Ioc_lt_top (μ := volume) (a := a) (b := b))⟩
  let Z (v : ℝ × Ω) := G (H v)
  have hZ : Measurable Z := hG.comp hH
  have hZI : Integrable Z (I.prod P) :=
    Integrable.of_bound hZ.aestronglyMeasurable C (Eventually.of_forall fun v => hC (H v))
  simp only [intervalIntegral.integral_of_le hab]
  change (∫ t, ∫ w, G (Y.process t.toNNReal w) ∂P ∂I) = ∫ w, ∫ t, Z (t,w) ∂I ∂P
  calc
    _ = ∫ t, ∫ w, Z (t,w) ∂P ∂I := by
      apply integral_congr_ae
      filter_upwards with t
      apply integral_congr_ae
      filter_upwards [ae_restrict_of_ae hVersion (s := A)] with w hw
      simp only [Z,hw t]
    _ = _ := integral_integral_swap (f := fun t w => Z (t,w)) hZI
