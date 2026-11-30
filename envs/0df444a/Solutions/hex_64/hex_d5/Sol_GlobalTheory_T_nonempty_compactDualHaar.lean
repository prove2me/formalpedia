-- Prove2me | solution 1 for GlobalTheory.T.nonempty_compactDualHaar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T07:35:27.156519+00:00
-- url     : https://prove2.me/submissions/be316f1f-4bf3-425b-8f01-38718a5c9955

import Mathlib
import Definitions.hex_1a.hex_41.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NonemptyCompactDualHaar
import Definitions.hex_38.hex_1d.Def_Formalism_LocalToGlobal_BesselHermitianTheta_AllTied
import Definitions.hex_e9.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NonemptyCompactDualHaarStatement
import Theorems.hex_49.hex_91.Thm_GlobalTheory_CompactDualExists_nonempty_cdHaar


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta MeasureTheory
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : Nonempty CDHaar := by
  first | exact @GlobalTheory.CompactDualExists.nonempty_cdHaar | exact GlobalTheory.CompactDualExists.nonempty_cdHaar | (intros; apply GlobalTheory.CompactDualExists.nonempty_cdHaar <;> assumption)
end _root_.GlobalTheory.T
