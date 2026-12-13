-- Prove2me | solution 1 for KLP2012.Bridges.thresholdBoundaryComparison
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T16:19:21.261028+00:00
-- url     : https://prove2.me/submissions/38ea09fe-87aa-48b2-bf0b-5e1bf398a0d4

import Mathlib
open Set Filter
open scoped Topology
noncomputable section

theorem solution (G H : ℝ → ℝ) (r a b : ℝ) (hr : 0<r) (ha : 0≤a) (hb : 0≤b)
    (hMin : ∀ x≥0,H b≤H x)
    (hD : ∀ x>0,HasDerivAt H (r*(H x-G x)) x)
    (hAbove : ∀ x>0,a≤x → G x<H x) :
    b≤a ∧ (0<a → b<a) := by
  have hB (hb' : 0<b) : b<a := by
    by_contra hn
    have hA : a≤b := le_of_not_gt hn
    have hL : IsLocalMin H b := by
      filter_upwards [Ioi_mem_nhds hb'] with x hx
      exact hMin x (mem_Ioi.mp hx).le
    have hh := hL.deriv_eq_zero
    rw [(hD b hb').deriv] at hh
    exact (mul_pos hr (sub_pos.mpr (hAbove b hb' hA))).ne' hh
  rcases eq_or_lt_of_le hb with rfl|hl
  · exact ⟨ha,id⟩
  · exact ⟨(hB hl).le,fun _=>hB hl⟩
