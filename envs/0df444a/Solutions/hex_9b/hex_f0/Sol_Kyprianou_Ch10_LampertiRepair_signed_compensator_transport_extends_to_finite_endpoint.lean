-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.signed_compensator_transport_extends_to_finite_endpoint
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T08:10:17.362105+00:00
-- url     : https://prove2.me/submissions/d000dec9-1cb7-4e75-8fa0-e1eb230cbe16

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Probability.Martingale.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Topology.Order.IsLUB
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Theorems.hex_d7.hex_6b.Thm_Kyprianou_Ch10_LampertiRepair_occupation_strict_level_detected_at_earlier_physical_time

open MeasureTheory Set Filter Kyprianou.Ch10
open scoped ENNReal NNReal Topology
set_option autoImplicit false
set_option maxHeartbeats 650000

open scoped Topology

theorem solution
    {Ω : Type*} (Y : Time → Ω → Mass) (w : Ω) (b : Time)
    (hFin : Clock.occupation Y w b ≠ ⊤)
    (f g : ℝ → ℝ)
    (hf : ∀ a z : ℝ, IntervalIntegrable f volume a z)
    (hg : ∀ a z : ℝ, IntervalIntegrable g volume a z)
    (hTransport : ∀ t < b,
      (∫ s in Ioc (0 : ℝ) (t : ℝ), f s) =
        ∫ u in Ioc (0 : ℝ) (Clock.occupation Y w t).toReal, g u) :
    (∫ s in Ioc (0 : ℝ) (b : ℝ), f s) =
      ∫ u in Ioc (0 : ℝ) (Clock.occupation Y w b).toReal, g u := by
  by_cases hb0 : b = 0
  · subst b
    simp [Clock.occupation,Icc_self,Measure.restrict_singleton,Real.volume_singleton]
  have hb : 0 < b := pos_iff_ne_zero.mpr hb0
  obtain ⟨t,_,ht,hlim⟩ := exists_seq_strictMono_tendsto' hb
  let A := Clock.occupation Y w
  have hMon : Monotone A := by
    intro a z haz
    exact lintegral_mono_set (Icc_subset_Icc_right (NNReal.coe_le_coe.mpr haz))
  have hAL : Tendsto (fun n => A (t n)) atTop (𝓝 (A b)) := by
    apply tendsto_order.mpr
    constructor
    · intro l hl
      obtain ⟨s,hs,hls⟩ := Kyprianou.Ch10.LampertiRepair.occupation_strict_level_detected_at_earlier_physical_time Y w l b hl
      filter_upwards [hlim.eventually_const_lt hs] with n hn
      exact hls.trans_le (hMon hn.le)
    · intro u hu
      exact Eventually.of_forall (fun n => (hMon (ht n).2.le).trans_lt hu)
  have hc : Tendsto (fun n => (A (t n)).toReal) atTop (𝓝 (A b).toReal) :=
    (ENNReal.continuousAt_toReal hFin).tendsto.comp hAL
  have hft : Continuous (fun z : ℝ => ∫ s in (0:ℝ)..z, f s) :=
    intervalIntegral.continuous_primitive hf 0
  have hgt : Continuous (fun z : ℝ => ∫ s in (0:ℝ)..z, g s) :=
    intervalIntegral.continuous_primitive hg 0
  have hl := hft.continuousAt.tendsto.comp (NNReal.continuous_coe.continuousAt.tendsto.comp hlim)
  have hr := hgt.continuousAt.tendsto.comp hc
  have he (n : ℕ) : (∫ s in (0:ℝ)..(t n : ℝ), f s) = ∫ u in (0:ℝ)..(A (t n)).toReal, g u := by
    rw [intervalIntegral.integral_of_le NNReal.zero_le_coe,
      intervalIntegral.integral_of_le ENNReal.toReal_nonneg]
    exact hTransport _ (ht n).2
  have H := tendsto_nhds_unique hl (hr.congr (fun n => (he n).symm))
  rw [intervalIntegral.integral_of_le NNReal.zero_le_coe,
      intervalIntegral.integral_of_le ENNReal.toReal_nonneg] at H
  exact H
