-- Prove2me | solution 1 for GroundTheory.Automorphic.GodementJacquet.continuous_detModulusPow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T15:27:57.138724+00:00
-- url     : https://prove2.me/submissions/c8926bae-5fcc-4c18-a592-fd174a9637b0

import Mathlib
import Definitions.hex_46.hex_b0.Def_GroundTheory_AutomorphicForms_GL2_GJFEDefs
import Definitions.hex_90.hex_aa.Def_GroundTheory_AutomorphicForms_GL2_GJLeviZetaBlocks
import Definitions.hex_7d.hex_11.Def_GroundTheory_AutomorphicForms_MeasuresGL
import Definitions.hex_9d.hex_42.Def_GroundTheory_AutomorphicForms_GL2_IsAddHaarMeasureMatrixMeasureFinSq
import Theorems.hex_60.hex_ea.Thm_GroundTheory_Automorphic_GodementJacquet_detModulusPow_eq_leftModulus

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
variable [MeasurableSpace (GL (Fin m) F)] [BorelSpace (GL (Fin m) F)]
variable [MeasurableSpace F] [BorelSpace F]
namespace GroundTheory.Automorphic.GodementJacquet
theorem _root_.solution : Continuous (detModulusPow (F := F) (m := m)) := by
  have : (detModulusPow (F := F) (m := m)) = fun g => (Measures.glChart F m).leftModulus g :=
    funext detModulusPow_eq_leftModulus
  rw [this]
  borelize F (GL (Fin m) F)
  exact Measures.LinearChart.continuous_leftModulus _
end GroundTheory.Automorphic.GodementJacquet
