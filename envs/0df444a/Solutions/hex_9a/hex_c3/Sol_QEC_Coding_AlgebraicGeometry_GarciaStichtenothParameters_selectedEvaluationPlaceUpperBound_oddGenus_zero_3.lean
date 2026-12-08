-- Prove2me | solution 3 for QEC.Coding.AlgebraicGeometry.GarciaStichtenothParameters.selectedEvaluationPlaceUpperBound_oddGenus_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:42:17.537488+00:00
-- url     : https://prove2.me/submissions/b17a16b5-5bfe-4bf6-ae91-fee07b422509

import Mathlib
import Definitions.hex_c6.hex_25.Def_QEC_Coding_AlgebraicGeometry_Towers_GarciaStichtenothParameters
set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.AlgebraicGeometry QEC.Coding.AlgebraicGeometry.GarciaStichtenothParameters
theorem solution :
    selectedEvaluationPlaceUpperBound (oddGenus 0) = 1005676 := by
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
  | (try unfold selectedEvaluationPlaceUpperBound; try unfold oddGenus; first | rfl | simp_all | ring | omega | grind | aesop)
