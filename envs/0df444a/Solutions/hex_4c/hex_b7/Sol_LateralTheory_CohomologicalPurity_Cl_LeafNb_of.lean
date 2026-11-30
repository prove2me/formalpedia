-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.Cl.LeafNb_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T19:58:20.645992+00:00
-- url     : https://prove2.me/submissions/3beaf68a-a78d-45c2-9cf0-47474137e67c

import Definitions.hex_a6.hex_fe.Def_Development_EtaleCohomology_CohomologicalPurity_LeafClCut
import Definitions.hex_c2.hex_99.Def_Development_EtaleCohomology_CohomologicalPurity_LeafNbPf
import Theorems.hex_80.hex_9c.Thm_LateralTheory_CohomologicalPurity_NbPf_nb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite
namespace LateralTheory.CohomologicalPurity.Cl
theorem _root_.solution (hE : LateralTheory.CohomologicalPurity.LeafExc) : LateralTheory.CohomologicalPurity.Cl.LeafNb := LateralTheory.CohomologicalPurity.NbPf.nb hE
end LateralTheory.CohomologicalPurity.Cl
