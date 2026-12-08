-- Prove2me | solution 3 for GroundTheory.Automorphic.GJMatrix.coe_matrixCoordHomeomorph
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:37:57.39178+00:00
-- url     : https://prove2.me/submissions/439ca066-6d9b-4726-b49e-dfd32d49e4b0

import Mathlib
import Definitions.hex_3f.hex_1a.Def_GroundTheory_AutomorphicForms_GL2_GJMatrixInfinite
import Definitions.hex_bd.hex_4c.Def_GroundTheory_AutomorphicForms_GL2_GJMatrixCoord
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.GJMatrix
open MeasureTheory Matrix
noncomputable section
variable {n X : Type*} [Fintype n]
omit [Fintype n]
theorem solution [TopologicalSpace X] :
    ⇑(matrixCoordHomeomorph n X) = matrixCoord := by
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
  | (try unfold matrixCoordHomeomorph; try unfold matrixCoord; first | rfl | simp_all | ring | omega | grind | aesop)
