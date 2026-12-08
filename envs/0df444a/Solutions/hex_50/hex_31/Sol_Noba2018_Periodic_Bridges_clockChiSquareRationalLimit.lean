-- Prove2me | solution 1 for Noba2018.Periodic.Bridges.clockChiSquareRationalLimit
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T20:41:40.433345+00:00
-- url     : https://prove2.me/submissions/8a9c6b9c-2fe2-4c6e-a36f-b4574d20f34d

import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic
open Filter
open scoped Topology
set_option autoImplicit false

theorem solution (c₀ c₁ c₂ : ℝ) :
    Tendsto (fun r : ℝ => r/(r+c₂)-2*(r/(r+c₁))+r/(r+c₀)) atTop (𝓝 0) := by
  have H (c : ℝ) : Tendsto (fun r : ℝ => r/(r+c)) atTop (𝓝 1) := by
    have hc : Tendsto (fun r : ℝ => r+c) atTop atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_id
    have ht := (tendsto_const_nhds (x := (1:ℝ))).sub (hc.const_div_atTop c)
    rw [sub_zero] at ht
    apply ht.congr'
    filter_upwards [hc.eventually_gt_atTop 0] with r hr
    field_simp [hr.ne']
    ring
  have h := ((H c₂).sub ((H c₁).const_mul 2)).add (H c₀)
  norm_num at h ⊢
  exact h
