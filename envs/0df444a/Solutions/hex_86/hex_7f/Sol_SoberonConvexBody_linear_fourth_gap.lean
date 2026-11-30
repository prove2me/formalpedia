-- Prove2me | solution 1 for SoberonConvexBody.linear_fourth_gap
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:11:16.217+00:00
-- url     : https://prove2.me/submissions/6cc453ab-ee00-41aa-a145-451f1a2325e3

import Mathlib
import Definitions.hex_5b.hex_e6.Def_SoberonConvexBody_WulffVolume
import Definitions.hex_9c.hex_68.Def_SoberonConvexBody_RadialComparison

set_option autoImplicit true
noncomputable section
open SoberonConvexBody
open Set Real MeasureTheory
namespace SoberonConvexBody
theorem _root_.solution {a : ℝ} (ha : |a| ≤ 1) :
    0 ≤ (1 + a / 4)^4 - (1 + a) ∧
      (1 + a / 4)^4 - (1 + a) ≤ a^2 / 2 := by
  have halow : -1 ≤ a := neg_le_of_abs_le ha
  have haup : a ≤ 1 := le_of_abs_le ha
  have ha2 : a^2 ≤ 1 := by
    calc
      a^2 = |a|^2 := by rw [sq_abs]
      _ ≤ (1 : ℝ)^2 := pow_le_pow_left₀ (abs_nonneg a) ha 2
      _ = 1 := by norm_num
  have hnum0 : 0 ≤ 96 + 16 * a + a^2 := by
    nlinarith
  have hnum128 : 96 + 16 * a + a^2 ≤ 128 := by
    nlinarith
  have hid :
      (1 + a / 4)^4 - (1 + a) =
        a^2 * (96 + 16 * a + a^2) / 256 := by
    ring
  rw [hid]
  constructor
  · positivity
  · have hmul := mul_le_mul_of_nonneg_left hnum128 (sq_nonneg a)
    nlinarith
end SoberonConvexBody
