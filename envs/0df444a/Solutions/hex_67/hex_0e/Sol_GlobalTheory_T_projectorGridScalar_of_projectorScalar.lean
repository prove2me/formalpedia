-- Prove2me | solution 1 for GlobalTheory.T.projectorGridScalar_of_projectorScalar
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:34:53.435159+00:00
-- url     : https://prove2.me/submissions/67e4f342-d7b4-4d78-9613-6e61679e7cdc

import Mathlib
import Definitions.hex_9b.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjectorGridScalarOfProjectorScalar
import Definitions.hex_c9.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NablaSchur
import Definitions.hex_a3.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjectorGridScalarOfProjectorScalarStatement
import Theorems.hex_30.hex_a4.Thm_GlobalTheory_LeviCut_gridScalar_of_stepScalar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.LeviCut
set_option maxHeartbeats 1000000
theorem solution : GlobalTheory.LeviCut.StepScalar → GlobalTheory.LeviCut.GridScalar := by
  first | exact @GlobalTheory.LeviCut.gridScalar_of_stepScalar | exact GlobalTheory.LeviCut.gridScalar_of_stepScalar | (intros; apply GlobalTheory.LeviCut.gridScalar_of_stepScalar <;> assumption)
