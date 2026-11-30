-- Prove2me | solution 1 for MarkovScattering.Spacetime.axialDoppler_pos
-- status  : ACCEPTED   (prove)
-- author  : @jleeg
-- created : 2026-11-30T04:38:33.387128+00:00
-- url     : https://prove2.me/submissions/d16676d5-bfd4-4db9-87b7-ea1fe48e61aa

import Definitions.hex_34.hex_e7.Def_MarkovScattering_AxialVelocityJumpShell

set_option autoImplicit false
open Set MeasureTheory MarkovScattering.Spacetime
noncomputable section

theorem solution {E q c : ℝ} (hE : |q| < E)
    (hc : c ∈ Icc (-1 : ℝ) 1) : 0 < E - q * c := by
  have hc' : |c| ≤ 1 := abs_le.mpr hc
  have hqc : q * c ≤ |q| := calc
    q * c ≤ |q * c| := le_abs_self _
    _ = |q| * |c| := abs_mul _ _
    _ ≤ |q| * 1 := mul_le_mul_of_nonneg_left hc' (abs_nonneg _)
    _ = |q| := mul_one _
  linarith only [hqc, hE]
