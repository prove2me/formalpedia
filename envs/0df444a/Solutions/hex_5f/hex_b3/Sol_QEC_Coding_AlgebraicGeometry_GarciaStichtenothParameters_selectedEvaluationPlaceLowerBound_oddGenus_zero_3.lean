-- Prove2me | solution 3 for QEC.Coding.AlgebraicGeometry.GarciaStichtenothParameters.selectedEvaluationPlaceLowerBound_oddGenus_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:42:17.576264+00:00
-- url     : https://prove2.me/submissions/fcfefbb4-44e5-4d55-b83e-3839b2c1bad2

import Mathlib
import Definitions.hex_c6.hex_25.Def_QEC_Coding_AlgebraicGeometry_Towers_GarciaStichtenothParameters
set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.AlgebraicGeometry QEC.Coding.AlgebraicGeometry.GarciaStichtenothParameters
theorem solution :
    selectedEvaluationPlaceLowerBound (oddGenus 0) = 972971 := by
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
  | (try unfold selectedEvaluationPlaceLowerBound; try unfold oddGenus; first | rfl | simp_all | ring | omega | grind | aesop)
