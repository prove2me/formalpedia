-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.signed_compensator_transport_extends_to_infinite_physical_endpoint
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T08:10:44.264382+00:00
-- url     : https://prove2.me/submissions/6aeb6a52-424a-493c-a35e-74e107b351fa

import Definitions.hex_8f.hex_65.Def_Kyprianou_Ch10_Core02
import Theorems.hex_46.hex_db.Thm_Kyprianou_Ch10_Bridges_occupation_inverse_below_total_progeny
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
open Kyprianou.Ch10
set_option autoImplicit false

theorem solution
    {Ω : Type} (Y : Time → Ω → Mass) (w : Ω)
    (hYm : Measurable (fun s : ℝ => Y s.toNNReal w))
    (hFin : Progeny.total Y w ≠ ⊤)
    (f g : ℝ → ℝ)
    (hf : IntegrableOn f (Ioi 0) volume)
    (hg : ∀ a z : ℝ, IntervalIntegrable g volume a z)
    (hTransport : ∀ t : Time,
      (∫ s in Ioc (0 : ℝ) (t : ℝ), f s) =
        ∫ u in Ioc (0 : ℝ) (Clock.occupation Y w t).toReal, g u) :
    (∫ s in Ioi (0 : ℝ), f s) = ∫ u in Ioc (0 : ℝ) (Progeny.total Y w).toReal, g u := by
  let A := Clock.occupation Y w
  have hMon : Monotone A := by
    intro a z haz
    exact lintegral_mono_set (Icc_subset_Icc_right (NNReal.coe_le_coe.mpr haz))
  have hAub (t : Time) : A t ≤ Progeny.total Y w :=
    lintegral_mono_set (show Icc (0:ℝ) (t : ℝ) ⊆ Ici 0 from fun _ hz => hz.1)
  have hAL : Tendsto A atTop (𝓝 (Progeny.total Y w)) := by
    apply tendsto_order.mpr
    constructor
    · intro l hl
      have hh := (Kyprianou.Ch10.Bridges.occupation_inverse_below_total_progeny Y w hYm l).mpr hl
      obtain ⟨z,hz,_⟩ := sInf_lt_iff.mp hh
      filter_upwards [eventually_ge_atTop z.toNNReal] with t ht
      exact hz.2.trans_le (hMon ht)
    · intro u hu
      exact Eventually.of_forall (fun t => (hAub t).trans_lt hu)
  have hc : Tendsto (fun t => (A t).toReal) atTop (𝓝 (Progeny.total Y w).toReal) :=
    (ENNReal.continuousAt_toReal hFin).tendsto.comp hAL
  have hgt : Continuous (fun z : ℝ => ∫ s in (0:ℝ)..z, g s) :=
    intervalIntegral.continuous_primitive hg 0
  have ht : Tendsto (fun t : Time => (t : ℝ)) atTop atTop := by
    apply tendsto_atTop.mpr
    intro b
    filter_upwards [eventually_ge_atTop b.toNNReal] with x hx
    exact (Real.le_coe_toNNReal b).trans (NNReal.coe_le_coe.mpr hx)
  have hLeft := intervalIntegral_tendsto_integral_Ioi (μ := volume) 0 hf ht
  have hRight := hgt.continuousAt.tendsto.comp hc
  have hEq (t : Time) : (∫ s in (0:ℝ)..(t : ℝ), f s) = ∫ u in (0:ℝ)..(A t).toReal, g u := by
    rw [intervalIntegral.integral_of_le NNReal.zero_le_coe,
      intervalIntegral.integral_of_le ENNReal.toReal_nonneg]
    exact hTransport t
  have H := tendsto_nhds_unique hLeft (hRight.congr (fun t => (hEq t).symm))
  rw [intervalIntegral.integral_of_le ENNReal.toReal_nonneg] at H
  exact H
