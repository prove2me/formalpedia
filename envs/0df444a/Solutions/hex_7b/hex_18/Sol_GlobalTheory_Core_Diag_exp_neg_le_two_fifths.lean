-- Prove2me | solution 1 for GlobalTheory.Core.Diag.exp_neg_le_two_fifths
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T15:01:18.887042+00:00
-- url     : https://prove2.me/submissions/15c56bf1-57c5-4a3d-9661-25cb2e112122

import Mathlib

theorem solution {x : ℝ} (hx : 2 ≤ x) : Real.exp (-x) ≤ 2 / 5 * Real.exp (-x / 2) := by
  have h1 : Real.exp (-x) = Real.exp (-x / 2) * Real.exp (-x / 2) := by
    rw [← Real.exp_add]; congr 1; ring
  have h2 : Real.exp (-x / 2) ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith)
  have h3 : Real.exp (-1) ≤ 2 / 5 := by
    rw [Real.exp_neg]
    have := Real.exp_one_gt_d9
    rw [inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]
    linarith
  have h4 := Real.exp_pos (-x / 2)
  rw [h1]; nlinarith
