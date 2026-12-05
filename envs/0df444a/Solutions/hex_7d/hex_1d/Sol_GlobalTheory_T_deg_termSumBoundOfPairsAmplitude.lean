-- Prove2me | solution 1 for GlobalTheory.T.deg_termSumBoundOfPairsAmplitude
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:10:55.868899+00:00
-- url     : https://prove2.me/submissions/1271700d-c219-4ec9-a8cf-b54f0f51be04

import Mathlib
import Definitions.hex_d7.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TermSumBoundOfPairsAmplitude
import Mathlib
import Definitions.hex_94.hex_53.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_TermSumBoundOfPairsAmplitude
import Definitions.hex_de.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TermSumBoundOfPairsAmplitudeStatement
import Theorems.hex_83.hex_a0.Thm_GlobalTheory_Core_Deg_termSumBound_of_pairsAmplitude
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000
theorem solution : GlobalTheory.Core.Deg.TermSumBoundOfPairsAmplitude := by
  first | exact @GlobalTheory.Core.Deg.termSumBound_of_pairsAmplitude | exact GlobalTheory.Core.Deg.termSumBound_of_pairsAmplitude | (intros; apply GlobalTheory.Core.Deg.termSumBound_of_pairsAmplitude <;> assumption)
