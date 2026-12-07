-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.volterra_time_sections_continuous
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T18:49:50.991728+00:00
-- url     : https://prove2.me/submissions/2cfaf50b-25d6-43c5-a8c2-bdf4bb3cde9f

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Instances.NNReal.Lemmas
import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01

open MeasureTheory Set Filter Kyprianou.Ch10
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem solution {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Y : Time → Ω → Mass) (hY : Measurable (fun z : Time × Ω => Y z.1 z.2))
    (H G : Mass → ℝ) (hG : Continuous G) (B : ℝ) (hBound : ∀ z, ‖G z‖ ≤ B)
    (c ψ T : ℝ)
    (hVol : ∀ t : Time, (∫ w, H (Y t w) ∂P) = c + ψ *
      (∫ s in Ioc (0 : ℝ) (t : ℝ), ∫ w, G (Y (Real.toNNReal s) w) ∂P)) :
    ContinuousOn (fun s : ℝ => ∫ w, H (Y (Real.toNNReal s) w) ∂P) (Icc 0 T) := by
  let F (z : ℝ × Ω) := G (Y z.1.toNNReal z.2)
  let g (s : ℝ) := ∫ w, F (s,w) ∂P
  have hF : Measurable F :=
    hG.measurable.comp (hY.comp ((measurable_real_toNNReal.comp measurable_fst).prodMk measurable_snd))
  have hg : Measurable g := hF.stronglyMeasurable.integral_prod_right'.measurable
  have hGb (s : ℝ) : ‖g s‖ ≤ B := by
    simpa [g] using (norm_integral_le_of_norm_le_const
      (μ := P) (f := fun w => F (s,w)) (Eventually.of_forall fun _ => hBound _))
  have hi : IntegrableOn g (Icc (0 : ℝ) T) := by
    letI : IsFiniteMeasure ((volume : Measure ℝ).restrict (Icc (0 : ℝ) T)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact isCompact_Icc.measure_lt_top⟩
    exact Integrable.of_bound hg.aestronglyMeasurable B (Eventually.of_forall hGb)
  have hc := (intervalIntegral.continuousOn_primitive hi).const_mul ψ
  have Hc : ContinuousOn (fun s => c + ψ * ∫ r in Ioc (0 : ℝ) s, g r) (Icc 0 T) :=
    continuousOn_const.add hc
  apply Hc.congr
  intro s hs
  have H := hVol (Real.toNNReal s)
  rwa [Real.coe_toNNReal _ hs.1] at H
