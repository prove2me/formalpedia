-- Prove2me | solution 1 for Kyprianou.Ch04.exercise45ClosedLimitTransferV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T09:04:31.4342+00:00
-- url     : https://prove2.me/submissions/b9c53336-0706-49f9-8340-83324f888ea9

import Mathlib
open Filter Set Topology
set_option autoImplicit false

/-- A full positive-cutoff limit also controls every left-limit selection near zero. -/
theorem solution (F G : ℝ → ℝ) (z : ℝ)
    (hF : Tendsto F (nhdsWithin 0 (Ioi 0)) (nhds z))
    (hG : ∀ a : ℝ, 0 < a → a < 1 →
      Tendsto F (nhdsWithin a (Iio a)) (nhds (G a))) :
    Tendsto G (nhdsWithin 0 (Ioi 0)) (nhds z) := by
  rw [Metric.tendsto_nhds] at hF ⊢
  intro ε hε
  have h := hF (ε / 2) (by positivity)
  have hU := eventually_nhdsWithin_iff.mp h
  obtain ⟨a,ha,hball⟩ := Metric.mem_nhds_iff.mp hU
  have hd : 0 < min a 1 := lt_min ha zero_lt_one
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Iio_mem_nhds hd)] with r hr hr'
  have hr0 : 0 < r := mem_Ioi.mp hr
  have hr1 : r < 1 := (mem_Iio.mp hr').trans_le (min_le_right a 1)
  have hra : r < a := (mem_Iio.mp hr').trans_le (min_le_left a 1)
  haveI : (nhdsWithin r (Iio r)).NeBot := nhdsLT_neBot r
  have hl : Tendsto (fun q => dist (F q) z) (nhdsWithin r (Iio r)) (nhds (dist (G r) z)) :=
    (hG r hr0 hr1).dist tendsto_const_nhds
  have hle : dist (G r) z ≤ ε / 2 := by
    apply le_of_tendsto hl
    filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (Ioi_mem_nhds hr0)] with q hq hq0
    have hqa : q < a := (mem_Iio.mp hq).trans hra
    have hqU : q ∈ Metric.ball (0 : ℝ) a := by
      rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos (mem_Ioi.mp hq0)]
      exact hqa
    exact (hball hqU hq0).le
  linarith
