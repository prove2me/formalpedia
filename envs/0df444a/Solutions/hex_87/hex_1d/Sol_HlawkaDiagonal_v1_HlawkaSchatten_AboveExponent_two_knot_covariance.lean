-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.two_knot_covariance
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-15T02:23:21.170858+00:00
-- url     : https://prove2.me/submissions/7d437f5d-9139-4033-8bb8-8e50e13b9bef

import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring


theorem solution {a b x0 x1 y0 y1 : ℝ} (hab : a+b=1) :
    a*x0*y0+b*x1*y1-(a*x0+b*x1)*(a*y0+b*y1) = a*b*(x0-x1)*(y0-y1) := by
  rw [show b=1-a by linarith only [hab]]
  ring
