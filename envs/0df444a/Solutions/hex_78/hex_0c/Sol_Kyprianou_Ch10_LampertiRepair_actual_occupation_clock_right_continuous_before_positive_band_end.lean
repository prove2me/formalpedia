-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.actual_occupation_clock_right_continuous_before_positive_band_end
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T08:12:51.749382+00:00
-- url     : https://prove2.me/submissions/a69752f3-1a3d-442b-b542-4a8182b8ec25

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Theorems.hex_8d.hex_2f.Thm_Kyprianou_Ch10_LampertiRepair_finite_band_population_supplies_clipped_positive_weight
import Theorems.hex_67.hex_9b.Thm_Kyprianou_Ch10_LampertiRepair_original_population_clock_stops_and_transports_compensator

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
open Kyprianou.Ch10
set_option autoImplicit false

theorem solution
    {Ω : Type*} (Y : Time → Ω → Mass) (w : Ω) (b : Time)
    (hY : Measurable (fun t : Time => Y t w))
    (d D : Time) (hd : 0 < d) (hdD : d ≤ D)
    (hBand : ∀ s ≤ b, (d : Mass) ≤ Y s w ∧ Y s w ≤ (D : Mass))
    (t : Time) (ht : t < b) :
    ContinuousWithinAt (Clock.occupation Y w) (Ici t) t := by
  obtain ⟨clip,hc,hi,hC,hEq⟩ :=
    Kyprianou.Ch10.LampertiRepair.finite_band_population_supplies_clipped_positive_weight
      (fun r => Y r w) hY d D hd hdD
  have hAgree : ∀ r ∈ Ioo (0 : ℝ) (b : ℝ), Y r.toNNReal w = clip r := by
    intro r hr
    have H := hBand r.toNNReal (Real.toNNReal_le_iff_le_coe.mpr hr.2.le)
    exact (hEq r H.1 H.2).symm
  obtain ⟨inv,hInv,hClock,_,_⟩ :=
    Kyprianou.Ch10.LampertiRepair.original_population_clock_stops_and_transports_compensator
      Y w clip b hc hi d (NNReal.coe_pos.mpr hd) (fun r => NNReal.coe_le_coe.mpr (hC r).1) hAgree
  let c (r : Time) := ENNReal.ofReal (∫ s in (0:ℝ)..(r:ℝ), (clip s : ℝ))
  have hCc : Continuous c :=
    ENNReal.continuous_ofReal.comp ((intervalIntegral.continuous_primitive hi 0).comp NNReal.continuous_coe)
  have he : Clock.occupation Y w =ᶠ[𝓝[≥] t] c := by
    have ht' : ∀ᶠ r : Time in 𝓝[≥] t, r < b := nhdsWithin_le_nhds (Iio_mem_nhds ht)
    exact ht'.mono (fun r hr => hClock r hr.le)
  exact hCc.continuousAt.continuousWithinAt.congr_of_eventuallyEq he (hClock t ht.le)
