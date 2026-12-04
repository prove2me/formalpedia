-- Prove2me | solution 1 for RoughSurfaceScattering.helmholtz_zero_extension_analytic
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-04T04:20:11.45394+00:00
-- url     : https://prove2.me/submissions/54fad70d-0441-485d-9aac-93357f0ffc0f
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic
import Theorems.hex_cd.hex_bb.Thm_RoughSurfaceScattering_helmholtz_weak_continuous_analytic
import Theorems.hex_72.hex_3c.Thm_RoughSurfaceScattering_helmholtz_zero_extension_weak

open MeasureTheory Filter Topology
open RoughSurfaceScattering

theorem solution (k : ℝ) (hk : 0 < k) (c d : ℝ) (hcd : c < d)
    (v : R2 → ℂ)
    (hv : ContDiffOn ℝ 2 v {x | c < x 1 ∧ x 1 < d})
    (hH : IsHelmholtzOn {x | c < x 1 ∧ x 1 < d} k v)
    (h0 : ∀ t : ℝ, Tendsto v (𝓝[{x | c < x 1 ∧ x 1 < d}] (pt t c)) (𝓝 0))
    (h1 : ∀ t : ℝ, Tendsto (fun x => fderiv ℝ v x (pt 0 1))
      (𝓝[{x | c < x 1 ∧ x 1 < d}] (pt t c)) (𝓝 0)) :
    AnalyticOnNhd ℝ (fun x : R2 => if c < x 1 then v x else 0) {x | x 1 < d} := by
  obtain ⟨hc, hw⟩ := helmholtz_zero_extension_weak k hk c d hcd v hv hH h0 h1
  exact helmholtz_weak_continuous_analytic k {x | x 1 < d}
    (isOpen_lt (by fun_prop) continuous_const) _ hc hw
