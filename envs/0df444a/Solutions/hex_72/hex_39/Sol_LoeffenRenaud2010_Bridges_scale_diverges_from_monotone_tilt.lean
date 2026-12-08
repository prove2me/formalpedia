-- Prove2me | solution 1 for LoeffenRenaud2010.Bridges.scale_diverges_from_monotone_tilt
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T11:27:22.093328+00:00
-- url     : https://prove2.me/submissions/4a079fe0-8b8c-4f70-9a63-e8edb34f5d3b

import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic.Linarith

open Set Filter
set_option autoImplicit false

theorem solution (W : ℝ → ℝ) (φ : ℝ) (hφ : 0 < φ) (hW : 0 < W 1)
    (hmon : MonotoneOn (fun x : ℝ => Real.exp (-φ*x) * W x) (Ioi 0)) :
    Tendsto W atTop atTop := by
  let c := Real.exp (-φ) * W 1
  have hc : 0 < c := mul_pos (Real.exp_pos _) hW
  have hlin : Tendsto (fun x : ℝ => φ*x) atTop atTop := by
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [eventually_ge_atTop (b/φ)] with x hx
    exact (div_le_iff₀ hφ).1 hx |>.trans_eq (mul_comm x φ)
  have he := Real.tendsto_exp_atTop.comp hlin
  apply tendsto_atTop.2
  intro b
  filter_upwards [eventually_ge_atTop (1 : ℝ), he.eventually_ge_atTop (b/c)] with x hx hbx
  have hx0 : 0 < x := by linarith
  have hm := hmon (show (1 : ℝ) ∈ Ioi 0 by norm_num) hx0 hx
  change Real.exp (-φ*1)*W 1 ≤ Real.exp (-φ*x)*W x at hm
  rw [mul_one] at hm
  have H := mul_le_mul_of_nonneg_right hm (Real.exp_nonneg (φ*x))
  have hcancel : Real.exp (-φ*x) * W x * Real.exp (φ*x) = W x := by
    rw [mul_right_comm, ← Real.exp_add, show -φ*x + φ*x = 0 by ring, Real.exp_zero, one_mul]
  rw [hcancel] at H
  exact ((div_le_iff₀ hc).1 hbx).trans (by simpa [mul_comm] using (show c * Real.exp (φ*x) ≤ W x from H))
