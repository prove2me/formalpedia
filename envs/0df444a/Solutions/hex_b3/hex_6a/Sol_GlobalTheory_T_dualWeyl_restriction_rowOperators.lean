-- Prove2me | solution 1 for GlobalTheory.T.dualWeyl_restriction_rowOperators
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T10:12:03.023694+00:00
-- url     : https://prove2.me/submissions/6fb2b4bd-1c74-4a32-b1c9-eb8e598641d9

import Mathlib
import Definitions.hex_0d.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualWeylRestrictionRowOperators
import Definitions.hex_c9.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NablaSchur
import Definitions.hex_53.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualWeylRestrictionRowOperatorsStatement
import Theorems.hex_fd.hex_8b.Thm_GlobalTheory_LeviCut_dualWeyl_resDer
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
theorem solution : GlobalTheory.LeviCut.ResDer := by
  first | exact @GlobalTheory.LeviCut.dualWeyl_resDer | exact GlobalTheory.LeviCut.dualWeyl_resDer | (intros; apply GlobalTheory.LeviCut.dualWeyl_resDer <;> assumption)
