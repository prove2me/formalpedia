-- Prove2me | solution 1 for RoughSurfaceScattering.halfplane_dprc_of_sommerfeld
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-11-27T14:04:56.278382+00:00
-- url     : https://prove2.me/submissions/a53acb54-03da-4710-a69f-4ad58e190989

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic
import Theorems.hex_df.hex_52.Thm_RoughSurfaceScattering_halfplane_green_limit
import Theorems.hex_9c.hex_6e.Thm_RoughSurfaceScattering_halfplane_kernel_integrable

open MeasureTheory Metric Filter Topology
open RoughSurfaceScattering

theorem solution (k : ℝ) (hk : 0 < k) (h : ℝ) (z : R2) (hz : h < z 1)
    (v : R2 → ℂ) (hv : ContDiffOn ℝ 2 v {x | x 1 < z 1})
    (hH : IsHelmholtzOn {x | x 1 < z 1} k v)
    (hdec : ∃ C : ℝ, ∀ x : R2, x 1 ≤ h → 1 ≤ ‖x - z‖ →
      ‖v x‖ ≤ C * ‖x - z‖ ^ (-(1 / 2 : ℝ)) ∧
      ‖fderiv ℝ v x‖ ≤ C * ‖x - z‖ ^ (-(1 / 2 : ℝ)) ∧
      ‖fderiv ℝ v x (‖x - z‖⁻¹ • (x - z)) - Complex.I * k * v x‖ ≤ C * ‖x - z‖ ^ (-(3 / 2 : ℝ))) :
    ∀ x ∈ Uminus h, v x = -2 * ∫ t, dPhi_dy2 k x (pt t h) * v (pt t h) := by
  intro x hx
  have hlim := halfplane_green_limit k hk h z hz v hv hH hdec x hx
  have hint := halfplane_kernel_integrable k hk h z hz v hv hH hdec x hx
  have hI : Tendsto (fun R : ℝ => ∫ t in (-R)..R, dPhi_dy2 k x (pt t h) * v (pt t h)) atTop
      (𝓝 (∫ t, dPhi_dy2 k x (pt t h) * v (pt t h))) :=
    intervalIntegral_tendsto_integral hint tendsto_neg_atTop_atBot tendsto_id
  exact tendsto_nhds_unique hlim (hI.const_mul (-2))
