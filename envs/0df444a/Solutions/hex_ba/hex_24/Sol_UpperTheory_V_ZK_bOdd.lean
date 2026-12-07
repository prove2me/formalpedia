-- Prove2me | solution 1 for UpperTheory.V.ZK.bOdd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T21:04:04.724937+00:00
-- url     : https://prove2.me/submissions/9bca1482-4d7b-410e-b3e2-a8ed2a5fbbf9

import Definitions.hex_56.hex_bc.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_TorsionIntegers_Bridge
import Definitions.hex_d9.hex_9a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ClassCounting_BOdd
import Theorems.hex_02.hex_8b.Thm_PositivityTheory_KB_bOdd_zk


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

namespace UpperTheory.V.ZK
theorem _root_.solution : UpperTheory.V.ZK.BOdd := PositivityTheory.KB.bOdd_zk
end UpperTheory.V.ZK
