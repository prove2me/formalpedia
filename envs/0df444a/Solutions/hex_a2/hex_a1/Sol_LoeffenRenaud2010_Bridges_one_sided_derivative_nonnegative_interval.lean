-- Prove2me | solution 1 for LoeffenRenaud2010.Bridges.one_sided_derivative_nonnegative_interval
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T11:38:28.418834+00:00
-- url     : https://prove2.me/submissions/1110808c-d2b0-44db-b269-97daaaba5c9c

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith

open Set Filter
open scoped Topology
set_option autoImplicit false

theorem solution (f : ℝ → ℝ) (x y : ℝ) (hxy : x ≤ y)
    (hc : ContinuousOn f (Icc x y))
    (hder : ∀ a ∈ Ico x y, ∃ d : ℝ, 0 ≤ d ∧ HasDerivWithinAt f d (Ioi a) a) :
    f x ≤ f y := by
  by_contra! h
  have hxy' : x < y := hxy.lt_of_ne (by rintro rfl; exact lt_irrefl _ h)
  let ε : ℝ := (f x-f y)/(2*(y-x))
  have he : 0 < ε := div_pos (sub_pos.mpr h) (by linarith)
  let g : ℝ → ℝ := fun a => f a + ε*a
  have hg : ContinuousOn g (Icc x y) :=
    hc.add (continuous_const.mul continuous_id).continuousOn
  have hxyg : g y < g x := by
    have H : ε*(y-x) = (f x - f y)/2 := by
      dsimp [ε]
      field_simp [sub_ne_zero.mpr hxy'.ne']
    dsimp [g]
    nlinarith
  obtain ⟨z,hz,hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hxy) hg
  have hzy : z < y := by
    apply hz.2.lt_of_ne
    rintro rfl
    exact hxyg.not_ge (hmax (left_mem_Icc.mpr hxy))
  obtain ⟨d,hd,hzD⟩ := hder z ⟨hz.1,hzy⟩
  have hpos : 0 < d+ε := by linarith
  have hgd : HasDerivWithinAt g (d+ε) (Ioi z) z :=
    hzD.add (hasDerivAt_const_mul ε).hasDerivWithinAt
  have hxD := (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).1 hgd
  have hp := (tendsto_order.1 hxD).1 0 hpos
  have hy : Iio y ∈ 𝓝[>] z := nhdsWithin_le_nhds (Iio_mem_nhds hzy)
  have hevent : ∀ᶠ u in 𝓝[>] z, 0 < slope g z u ∧ z < u ∧ u < y := by
    filter_upwards [hp,self_mem_nhdsWithin,hy] with u hu hu' hu''
    exact ⟨hu,hu',hu''⟩
  obtain ⟨u,hu,hzu,huy⟩ := hevent.exists
  have hgreat : g u ≤ g z := hmax ⟨hz.1.trans hzu.le,huy.le⟩
  rw [slope_def_field] at hu
  exact (not_lt_of_ge (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hgreat) (sub_nonneg.mpr hzu.le))) hu
