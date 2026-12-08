-- Prove2me | solution 3 for QEC.Coding.AlgebraicGeometry.GarciaStichtenothParameters.selectedCodeDimension_oddGenus_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:39:53.340252+00:00
-- url     : https://prove2.me/submissions/abbc5c1a-e73d-424a-9809-db1c95944b65

import Mathlib
import Definitions.hex_c6.hex_25.Def_QEC_Coding_AlgebraicGeometry_Towers_GarciaStichtenothParameters
set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.AlgebraicGeometry QEC.Coding.AlgebraicGeometry.GarciaStichtenothParameters
theorem solution : selectedCodeDimension (oddGenus 0) = 114468 := by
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
  | (try unfold selectedCodeDimension; try unfold oddGenus; first | rfl | simp_all | ring | omega | grind | aesop)
