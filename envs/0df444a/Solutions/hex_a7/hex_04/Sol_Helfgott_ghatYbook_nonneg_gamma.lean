-- Prove2me | solution 1 for Helfgott.ghatYbook_nonneg_gamma
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T02:35:04.400547+00:00
-- url     : https://prove2.me/submissions/f32bec71-fed2-42d0-8c1a-d2ba645e3f02

import Mathlib
import Definitions.hex_4d.hex_57.Def_Helfgott_MinorTotalNumericsGamma

open Helfgott

theorem solution {y n : ℝ} (hy : 1 ≤ y) (hn : 0 < n) : 0 ≤ ghatYbook y n := by
  have hfun : 0 ≤ hfunbook y := by
    unfold hfunbook
    have hy0 : (0:ℝ) ≤ y := by linarith
    have h1 : (0:ℝ) ≤ y ^ (-1 / 6 : ℝ) := Real.rpow_nonneg hy0 _
    have h2 : (0:ℝ) ≤ Real.log y := Real.log_nonneg hy
    have h3 : (0:ℝ) ≤ Real.log y ^ (3 / 2 : ℝ) := Real.rpow_nonneg h2 _
    have h4 : (0:ℝ) ≤ y ^ (-1 / 3 : ℝ) := Real.rpow_nonneg hy0 _
    have h5 : (0:ℝ) ≤ 0.276 * y ^ (-1 / 6 : ℝ) * Real.log y ^ (3 / 2 : ℝ) := by positivity
    have h6 : (0:ℝ) ≤ 1234 * y ^ (-1 / 3 : ℝ) * Real.log y := by positivity
    linarith
  unfold ghatYbook
  have hm : 0 ≤ max (gxbook y n) (hfunbook y) := le_trans hfun (le_max_right _ _)
  have h1 : (0:ℝ) ≤ 1.398 * max (gxbook y n) (hfunbook y) := mul_nonneg (by norm_num) hm
  have hq : (0:ℝ) ≤ 670 / n := div_nonneg (by norm_num) hn.le
  have h2 : (0:ℝ) ≤ 17 * (670 / n) ^ 3 / 3 := by positivity
  linarith

