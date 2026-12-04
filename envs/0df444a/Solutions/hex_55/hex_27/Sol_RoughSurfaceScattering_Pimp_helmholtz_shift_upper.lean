-- Prove2me | solution 1 for RoughSurfaceScattering.Pimp_helmholtz_shift_upper
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-04T08:56:05.518159+00:00
-- url     : https://prove2.me/submissions/244d77e5-3007-46dc-9c58-1e59f982cd92

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic
import Theorems.hex_c6.hex_97.Thm_RoughSurfaceScattering_Pimp_integrand_helmholtz_identity
import Theorems.hex_8f.hex_96.Thm_RoughSurfaceScattering_Pimp_laplacian_under_integral
import Theorems.hex_3a.hex_6d.Thm_RoughSurfaceScattering_Pimp_antiderivative_limits

open MeasureTheory Filter Topology
open RoughSurfaceScattering

theorem solution (k : ℝ) (hk : 0 < k) (r x : R2)
    (hx : r 1 < x 1) :
    Laplacian.laplacian (fun x' => Pimp k 1 (x' - r)) x + (k : ℂ) ^ 2 * Pimp k 1 (x - r) = 0 := by
  obtain ⟨hB, hint⟩ := Pimp_laplacian_under_integral k hk r x hx
  have hz : 0 < (x - r) 1 := by simp; linarith
  obtain ⟨hc, h0, hlim⟩ := Pimp_antiderivative_limits k hk (x - r) hz
  rw [hB]
  have := integral_Ioi_of_hasDerivAt_of_tendsto hc
    (fun t ht => Pimp_integrand_helmholtz_identity k hk r x hx t ht) hint hlim
  rw [this]
  exact sub_eq_zero.mpr h0.symm
