-- Prove2me | solution 1 for GlobalTheory.T.flat_cubical_statement
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T15:24:11.411708+00:00
-- url     : https://prove2.me/submissions/1740fb1a-e001-494a-b78a-f5a2475b8c61

import Mathlib
import Definitions.hex_b6.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatCubicalStatement
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_46.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatCubicalStatementStatement
import Theorems.hex_4d.hex_eb.Thm_GlobalTheory_FlatCubicalProof_flatCubical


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
theorem _root_.solution : GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe.FlatCubical := by
  first | exact @GlobalTheory.FlatCubicalProof.flatCubical | exact GlobalTheory.FlatCubicalProof.flatCubical | (intros; apply GlobalTheory.FlatCubicalProof.flatCubical <;> assumption)
end _root_.GlobalTheory.T
