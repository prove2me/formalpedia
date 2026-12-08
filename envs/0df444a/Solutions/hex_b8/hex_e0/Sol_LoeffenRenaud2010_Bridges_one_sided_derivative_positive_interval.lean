-- Prove2me | solution 1 for LoeffenRenaud2010.Bridges.one_sided_derivative_positive_interval
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T11:38:46.281137+00:00
-- url     : https://prove2.me/submissions/902aad09-ce00-4bd4-bd85-0c41ee5195ed

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith

open Set Filter
open scoped Topology
set_option autoImplicit false

theorem solution (f : ℝ → ℝ) (x y : ℝ) (hxy : x < y)
    (hc : ContinuousOn f (Icc x y))
    (hder : ∀ a ∈ Ico x y, ∃ d : ℝ, 0 < d ∧ HasDerivWithinAt f d (Ioi a) a) :
    f x < f y := by
  by_contra! h
  obtain ⟨z,hz,hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hxy.le) hc
  obtain ⟨a,ha,hay,hamax⟩ :
    ∃ a : ℝ, a ∈ Icc x y ∧ a < y ∧ IsMaxOn f (Icc x y) a := by
    by_cases hzy : z = y
    · exact ⟨x,left_mem_Icc.mpr hxy.le,hxy,fun u hu => (hmax hu).trans (hzy ▸ h)⟩
    · exact ⟨z,hz,hz.2.lt_of_ne hzy,hmax⟩
  obtain ⟨d,hd,hd'⟩ := hder a ⟨ha.1,hay⟩
  have hD := (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).1 hd'
  have hp := (tendsto_order.1 hD).1 0 hd
  have hy : Iio y ∈ 𝓝[>] a := nhdsWithin_le_nhds (Iio_mem_nhds hay)
  have hevent : ∀ᶠ u in 𝓝[>] a, 0 < slope f a u ∧ a < u ∧ u < y := by
    filter_upwards [hp,self_mem_nhdsWithin,hy] with u hu hu' hu''
    exact ⟨hu,hu',hu''⟩
  obtain ⟨u,hu,hau,huy⟩ := hevent.exists
  have hgreat : f u ≤ f a := hamax ⟨ha.1.trans hau.le,huy.le⟩
  rw [slope_def_field] at hu
  exact (not_lt_of_ge (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hgreat) (sub_nonneg.mpr hau.le))) hu
