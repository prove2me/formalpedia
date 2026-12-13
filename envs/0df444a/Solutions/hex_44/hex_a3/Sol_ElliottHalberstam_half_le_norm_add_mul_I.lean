-- Prove2me | solution 1 for ElliottHalberstam.half_le_norm_add_mul_I
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:13:35.038003+00:00
-- url     : https://prove2.me/submissions/6798ebce-82fa-4976-aa20-c471411d46de

import Mathlib
import Definitions.hex_b1.hex_b6.Def_EH_PerronKernel

open MeasureTheory Complex Real Set Filter FourierTransform
open ElliottHalberstam
theorem solution {c : ℝ} (hc : 1 ≤ c) (ξ : ℝ) :
    (1 + |ξ|) / 2 ≤ ‖(c : ℂ) + 2 * π * ξ * I‖ := by
  have hre : ((c : ℂ) + 2 * π * ξ * I).re = c := by simp
  have him : ((c : ℂ) + 2 * π * ξ * I).im = 2 * π * ξ := by simp
  have h1 := Complex.abs_re_le_norm ((c : ℂ) + 2 * π * ξ * I)
  have h2 := Complex.abs_im_le_norm ((c : ℂ) + 2 * π * ξ * I)
  rw [hre, abs_of_pos (by linarith)] at h1
  rw [him, abs_mul, abs_of_pos (by positivity)] at h2
  have hπ : 3 < π := Real.pi_gt_three
  have : |ξ| ≤ 2 * π * |ξ| := by nlinarith [abs_nonneg ξ]
  linarith
