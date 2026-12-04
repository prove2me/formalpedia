-- Prove2me | solution 1 for Formalism.L2.DIV.Cons.rdTie
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T16:00:02.671151+00:00
-- url     : https://prove2.me/submissions/07569441-b7e1-4563-9dd1-934802346c4a

import Definitions.hex_7a.hex_1c.Def_Formalism_LocalToGlobal_Divisibility_RecBridge
import Definitions.hex_43.hex_96.Def_Formalism_LocalToGlobal_Divisibility_DivisibilityConstruction_RBNum
import Theorems.hex_83.hex_aa.Thm_Formalism_FrobeniusOrbits_DiscrB_rdE
import Theorems.hex_0c.hex_17.Thm_Formalism_L2_DIV_ofRecord_rd


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV Formalism.L2.DIV.Cons
open Formalism.L2.DIV
variable {D : D7}
namespace Formalism.L2.DIV.Cons
theorem _root_.solution (L : SizeData₂ D) (Del h0 : ℕ) : (ofRecord D L Del h0).rd = D.host.rdE := ofRecord_rd D L Del h0
end Formalism.L2.DIV.Cons
