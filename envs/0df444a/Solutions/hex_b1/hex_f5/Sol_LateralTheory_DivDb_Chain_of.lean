-- Prove2me | solution 1 for LateralTheory.DivDb.Chain_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T18:59:13.329901+00:00
-- url     : https://prove2.me/submissions/40c3e1e9-e6cc-41d1-9cc3-0344d7858856

import Definitions.hex_42.hex_24.Def_Development_EtaleCohomology_DivisorCycles_CycleCount
import Definitions.hex_07.hex_50.Def_Development_EtaleCohomology_DivisorCycles_ChainPf
import Theorems.hex_17.hex_8d.Thm_LateralTheory_DivDb_ChainPf_chain_of

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MvPolynomial
namespace LateralTheory.DivDb
theorem _root_.solution : LateralTheory.DivDb.Chain := LateralTheory.DivDb.ChainPf.chain_of
end LateralTheory.DivDb
