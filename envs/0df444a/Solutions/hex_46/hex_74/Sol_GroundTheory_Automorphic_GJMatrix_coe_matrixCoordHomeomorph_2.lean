-- Prove2me | solution 2 for GroundTheory.Automorphic.GJMatrix.coe_matrixCoordHomeomorph
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:02:17.885913+00:00
-- url     : https://prove2.me/submissions/c5f949ea-8cff-4592-82b2-1c20bda6bed4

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
  rfl
