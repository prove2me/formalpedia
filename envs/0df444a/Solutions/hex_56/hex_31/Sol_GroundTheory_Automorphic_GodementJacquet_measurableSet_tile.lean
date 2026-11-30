-- Prove2me | solution 1 for GroundTheory.Automorphic.GodementJacquet.measurableSet_tile
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T15:30:06.994334+00:00
-- url     : https://prove2.me/submissions/ed5e3d9a-6232-4cbf-9cc7-492f50a9ba8b

import Mathlib
import Definitions.hex_46.hex_b0.Def_GroundTheory_AutomorphicForms_GL2_GJFEDefs
import Definitions.hex_90.hex_aa.Def_GroundTheory_AutomorphicForms_GL2_GJLeviZetaBlocks
import Definitions.hex_7d.hex_11.Def_GroundTheory_AutomorphicForms_MeasuresGL
import Definitions.hex_9d.hex_42.Def_GroundTheory_AutomorphicForms_GL2_IsAddHaarMeasureMatrixMeasureFinSq
import Theorems.hex_aa.hex_3e.Thm_GroundTheory_Automorphic_GodementJacquet_isOpen_tile

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.GodementJacquet
open Matrix GLnLocal MeasureTheory Measure GJMatrix
open scoped NNReal ENNReal Pointwise
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {m : ℕ}
namespace GroundTheory.Automorphic.GodementJacquet
theorem _root_.solution [MeasurableSpace (GL (Fin m) F)] [BorelSpace (GL (Fin m) F)] (j : ℤ) :
    MeasurableSet (tile F m j) :=
  (isOpen_tile j).measurableSet
end GroundTheory.Automorphic.GodementJacquet
