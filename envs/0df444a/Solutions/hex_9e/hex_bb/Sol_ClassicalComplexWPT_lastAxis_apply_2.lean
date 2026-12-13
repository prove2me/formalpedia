-- Prove2me | solution 2 for ClassicalComplexWPT.lastAxis_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:57:21.090587+00:00
-- url     : https://prove2.me/submissions/2db5366d-43f5-4873-a6e6-d5d4e14c6fd8

import Definitions.hex_07.hex_51.Def_ClassicalComplexWPT_ExactOrder
import Mathlib.Analysis.Analytic.ChangeOrigin
import Mathlib.Analysis.Analytic.Uniqueness
import Definitions.hex_ab.hex_16.Def_ClassicalComplexWPT_AnalyticSeries
set_option autoImplicit true
open ClassicalComplexWPT
theorem solution (n : ℕ) (w : ℂ) : lastAxis n w = (0, w) := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold lastAxis; first | rfl | simp_all | ring | omega | grind | aesop)
