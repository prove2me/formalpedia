-- Prove2me | solution 1 for GlobalTheory.T.completedHeckeL_bounded_in_vertical_strips
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T17:24:58.813239+00:00
-- url     : https://prove2.me/submissions/5fbc8116-a9c2-457d-97b4-cd5c0e5ff2bb

import Mathlib
import Definitions.hex_0c.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompletedHeckeLBoundedInVerticalStrips
import Definitions.hex_2d.hex_8c.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_CompletedLStripBounds
import Definitions.hex_73.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompletedHeckeLBoundedInVerticalStripsStatement
import Theorems.hex_de.hex_3c.Thm_GlobalTheory_HeckeStrip_completedLBoundedInStrips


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
theorem _root_.solution : GlobalTheory.IndefiniteRowSideFullHecke.CompletedLStripBounds.CompletedLBoundedInStrips := by
  first | exact @GlobalTheory.HeckeStrip.completedLBoundedInStrips | exact GlobalTheory.HeckeStrip.completedLBoundedInStrips | (intros; apply GlobalTheory.HeckeStrip.completedLBoundedInStrips <;> assumption)
end _root_.GlobalTheory.T
