-- Prove2me | solution 1 for MarkovScattering.BeamNormalAsymmetry.h_pi_sub
-- status  : ACCEPTED   (prove)
-- author  : @jleeg
-- created : 2026-11-30T05:59:05.724595+00:00
-- url     : https://prove2.me/submissions/4d2f57b2-f95a-4071-8115-e55d89c664f0

import Definitions.hex_b1.hex_1d.Def_MarkovScattering_BeamNormal
open MarkovScattering.BeamNormalAsymmetry
open Real Filter Topology



theorem solution (θ : ℝ) : h (π - θ) = - h θ := by
  have ht : Real.tan ((π - θ) / 2) = 1 / Real.tan (θ / 2) := by
    have : (π - θ) / 2 = π / 2 - θ / 2 := by ring
    rw [this, Real.tan_pi_div_two_sub]; simp [Real.tan_eq_sin_div_cos]
  unfold h
  rw [ht, Real.cos_pi_sub, Real.sin_pi_sub]
  have : Real.log ((1 / Real.tan (θ / 2)) ^ 2) = - Real.log (Real.tan (θ / 2) ^ 2) := by
    rw [one_div, inv_pow, Real.log_inv]
  rw [this]; ring_nf
