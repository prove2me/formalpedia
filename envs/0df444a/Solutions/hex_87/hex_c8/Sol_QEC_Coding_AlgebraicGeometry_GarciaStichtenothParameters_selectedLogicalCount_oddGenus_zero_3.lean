-- Prove2me | solution 3 for QEC.Coding.AlgebraicGeometry.GarciaStichtenothParameters.selectedLogicalCount_oddGenus_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:39:53.215921+00:00
-- url     : https://prove2.me/submissions/1e490fc8-555a-4be4-b319-d4ba7cdf1712

import Mathlib
import Definitions.hex_c6.hex_25.Def_QEC_Coding_AlgebraicGeometry_Towers_GarciaStichtenothParameters
set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.AlgebraicGeometry QEC.Coding.AlgebraicGeometry.GarciaStichtenothParameters
theorem solution : selectedLogicalCount (oddGenus 0) = 40881 := by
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
  | (try unfold selectedLogicalCount; try unfold oddGenus; first | rfl | simp_all | ring | omega | grind | aesop)
