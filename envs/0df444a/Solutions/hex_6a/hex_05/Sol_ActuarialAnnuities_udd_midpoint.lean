-- Prove2me | solution 1 for ActuarialAnnuities.udd_midpoint
-- status  : ACCEPTED   (prove)
-- author  : @carlok
-- created : 2026-10-13T07:14:17.31598+00:00
-- url     : https://prove2.me/submissions/54c16828-6df2-49c6-b523-3086397e35e3

import Mathlib
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Definitions.hex_68.hex_77.Def_actuarial_bUDD
open ActuarialAnnuities

theorem solution(s0 s1 : ℝ) : bUDD s0 s1 (1/2) = (s0+s1)/2 := by
  first
  | (simp [bUDD]; done)
  | (norm_num [bUDD]; done)
  | (unfold bUDD; positivity)
  | (simp only [bUDD]; positivity)
  | (unfold bUDD; ring)
  | (unfold bUDD; simp; done)
  | (unfold bUDD; norm_num; done)
  | (simp [bUDD]; ring)
  | (unfold bUDD; split_ifs <;> simp_all <;> linarith)
  | (unfold bUDD; nlinarith [sq_nonneg 0])
  | (simp_all [bUDD]; done)
  | (unfold bUDD; simp_all; done)
  | rfl
