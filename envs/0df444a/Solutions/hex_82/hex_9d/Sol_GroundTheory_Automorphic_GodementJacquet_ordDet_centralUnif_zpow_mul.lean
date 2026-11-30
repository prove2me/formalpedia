-- Prove2me | solution 1 for GroundTheory.Automorphic.GodementJacquet.ordDet_centralUnif_zpow_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T15:29:51.180138+00:00
-- url     : https://prove2.me/submissions/bb07b1c6-c97d-45e8-a7fc-12283ba68a98

import Mathlib
import Definitions.hex_46.hex_b0.Def_GroundTheory_AutomorphicForms_GL2_GJFEDefs
import Definitions.hex_90.hex_aa.Def_GroundTheory_AutomorphicForms_GL2_GJLeviZetaBlocks
import Definitions.hex_7d.hex_11.Def_GroundTheory_AutomorphicForms_MeasuresGL
import Definitions.hex_9d.hex_42.Def_GroundTheory_AutomorphicForms_GL2_IsAddHaarMeasureMatrixMeasureFinSq
import Theorems.hex_88.hex_f6.Thm_GroundTheory_Automorphic_GodementJacquet_ordDet_centralUnif
import Theorems.hex_1d.hex_93.Thm_GroundTheory_Automorphic_GodementJacquet_ordDet_zpow
import Theorems.hex_41.hex_63.Thm_GroundTheory_Automorphic_GodementJacquet_ordDet_mul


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
theorem _root_.solution (j : ℤ) (g : GL (Fin m) F) :
    ordDet (centralUnif F m ^ j * g) = j * m + ordDet g := by
  rw [ordDet_mul, ordDet_zpow, ordDet_centralUnif]
end GroundTheory.Automorphic.GodementJacquet
