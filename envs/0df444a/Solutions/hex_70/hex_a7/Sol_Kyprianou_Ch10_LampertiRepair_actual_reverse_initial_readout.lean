-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.actual_reverse_initial_readout
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T10:01:28.954742+00:00
-- url     : https://prove2.me/submissions/75a546b0-aace-4b77-805f-53a18e94d24e

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Tactic.Linarith

open MeasureTheory Set Filter Kyprianou.Ch10
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem solution {Ω : Type} (Y : Time → Ω → Mass) (w : Ω) (x : Time)
    (hx : 0 < x) (h0 : Y 0 w = (x : Mass))
    (hRC : ContinuousWithinAt (fun s => Y s w) (Ici (0 : Time)) 0) :
    Clock.inverse (Clock.occupation Y w) 0 = 0 ∧
      encodeKilled (some ((Y (Clock.inverse (Clock.occupation Y w) 0).toNNReal w).toReal)) =
        ((x : ℝ),0) := by
  let c : Mass := ((x / 2 : Time) : Mass)
  have hc : 0 < c := by
    exact ENNReal.coe_pos.mpr (div_pos hx (by norm_num))
  have hcx : c < Y 0 w := by
    rw [h0]
    exact ENNReal.coe_lt_coe.mpr (div_lt_self hx (by norm_num))
  have H := hRC.eventually (lt_mem_nhds hcx)
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhdsWithin_iff.mp H
  let e : Time := Real.toNNReal ε
  have he : (e : ℝ) = ε := Real.coe_toNNReal _ hε.le
  have clockPos (t : Time) (ht : 0 < t) (hte : t < e) : 0 < Clock.occupation Y w t := by
    have low (s : ℝ) (hs : s ∈ Icc (0:ℝ) (t : ℝ)) : c ≤ Y (Real.toNNReal s) w := by
      have hb : Real.toNNReal s ∈ Metric.ball (0 : Time) ε := by
        rw [Metric.mem_ball,NNReal.dist_eq,NNReal.coe_zero,sub_zero,
          Real.coe_toNNReal _ hs.1,abs_of_nonneg hs.1]
        exact hs.2.trans_lt (he ▸ NNReal.coe_lt_coe.mpr hte)
      exact (hball ⟨hb,show 0 ≤ Real.toNNReal s from zero_le⟩).le
    have hI : (∫⁻ s in Icc (0:ℝ) (t : ℝ), c ∂volume) ≤ Clock.occupation Y w t :=
      lintegral_mono_ae (ae_restrict_iff' measurableSet_Icc |>.mpr
        (Eventually.of_forall low))
    rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Icc,sub_zero] at hI
    exact (ENNReal.mul_pos hc.ne'
      (ENNReal.ofReal_pos.mpr (NNReal.coe_pos.mpr ht)).ne').trans_le hI
  have hInv : Clock.inverse (Clock.occupation Y w) 0 = 0 := by
    apply le_antisymm ?_ bot_le
    by_contra! h
    let upper := min e (Clock.inverse (Clock.occupation Y w) 0).toNNReal
    by_cases htop : Clock.inverse (Clock.occupation Y w) 0 = ⊤
    · have he' : 0 < e := Real.toNNReal_pos.mpr hε
      obtain ⟨t,ht,hte⟩ := exists_between he'
      have hB : Clock.inverse (Clock.occupation Y w) 0 ≤ (t : Mass) :=
        sInf_le ⟨ENNReal.coe_ne_top,by simpa using clockPos t ht hte⟩
      rw [htop] at hB
      exact ENNReal.coe_lt_top.not_ge hB
    · have hpos : 0 < upper := lt_min (Real.toNNReal_pos.mpr hε) (ENNReal.toNNReal_pos h.ne' htop)
      obtain ⟨t,ht,htu⟩ := exists_between hpos
      have hB : Clock.inverse (Clock.occupation Y w) 0 ≤ (t : Mass) :=
        sInf_le ⟨ENNReal.coe_ne_top,by simpa using clockPos t ht (htu.trans_le (min_le_left _ _))⟩
      have hLt : (t : Mass) < Clock.inverse (Clock.occupation Y w) 0 := by
        rw [← ENNReal.coe_toNNReal htop]
        exact ENNReal.coe_lt_coe.mpr (htu.trans_le (min_le_right _ _))
      exact hLt.not_ge hB
  exact ⟨hInv,by simp [hInv,h0,encodeKilled]⟩
