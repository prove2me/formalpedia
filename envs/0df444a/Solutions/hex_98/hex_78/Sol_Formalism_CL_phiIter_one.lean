-- Prove2me | solution 1 for Formalism.CL.phiIter_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T23:22:04.814034+00:00
-- url     : https://prove2.me/submissions/adda7434-3e52-4502-ba96-1a7746be3861

import Definitions.hex_04.hex_a8.Def_Formalism_WachModuleLifts_Statement
import Definitions.hex_12.hex_3e.Def_Formalism_WachModuleLifts_WachModuleProofs_LemmaCLower
import Theorems.hex_f5.hex_88.Thm_P2M_Formalism_CL_phiIter_succ__03001f967bb4

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset
noncomputable section
open Formalism Formalism.CL
variable {p : ℕ} [hp : Fact p.Prime]
namespace Formalism.CL
theorem _root_.solution : phiIter p 1 = phiPoly p := by
  rw [phiIter_succ', show phiIter p 0 = Polynomial.X from rfl, Polynomial.comp_X]
end Formalism.CL
