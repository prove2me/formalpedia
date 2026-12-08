-- Prove2me | solution 3 for Sendov.continuous_rpow_const
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:42:37.359385+00:00
-- url     : https://prove2.me/submissions/84c55891-c1d3-41d8-9842-4702eb8d96d9

import Definitions.hex_4f.hex_fb.Def_Sendov_Common_Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Definitions.hex_27.hex_c6.Def_Sendov_Common_Rpow
set_option autoImplicit false
open Sendov
open MeasureTheory
theorem solution {e : ℝ} (he : 0 ≤ e) : Continuous fun x : ℝ => x ^ e := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
