-- Prove2me | solution 1 for GlobalTheory.T.dualWeylLattice_subst_increasing_map_stable
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T07:33:45.697327+00:00
-- url     : https://prove2.me/submissions/95757dd6-9e63-49be-8eb2-8e5a3b10d2c7

import Mathlib
import Definitions.hex_18.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualWeylLatticeSubstIncreasingMapStable
import Definitions.hex_c9.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NablaSchur
import Definitions.hex_6a.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualWeylLatticeSubstIncreasingMapStableStatement
import Theorems.hex_7b.hex_9f.Thm_GlobalTheory_LeviCut_substMem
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
theorem solution : GlobalTheory.LeviCut.SubstMem := by
  first | exact @GlobalTheory.LeviCut.substMem | exact GlobalTheory.LeviCut.substMem | (intros; apply GlobalTheory.LeviCut.substMem <;> assumption)
