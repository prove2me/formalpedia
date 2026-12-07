-- Prove2me | solution 1 for GlobalTheory.T.termPairs_rowLattice_counted_via_embeddings
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T00:29:03.106964+00:00
-- url     : https://prove2.me/submissions/33ffe408-1795-47b7-a0cb-5c5a9660dd1e

import Mathlib
import Definitions.hex_a4.hex_85.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TermPairsRowLatticeCountedViaEmbeddings
import Mathlib
import Definitions.hex_8e.hex_98.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_PerRowC
import Definitions.hex_09.hex_02.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TermPairsRowLatticeCountedViaEmbeddingsStatement
import Theorems.hex_8c.hex_1e.Thm_GlobalTheory_TypeAsm_perRowC


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : GlobalTheory.TypeAsm.PerRowC := by
  first | exact @GlobalTheory.TypeAsm.perRowC | exact GlobalTheory.TypeAsm.perRowC | (intros; apply GlobalTheory.TypeAsm.perRowC <;> assumption)
end _root_.GlobalTheory.T
