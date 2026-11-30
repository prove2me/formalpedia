-- Prove2me | solution 1 for division_transfer_ranks
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T15:25:11.246081+00:00
-- url     : https://prove2.me/submissions/3a2b8715-85dd-4225-bb28-7ecf7ee2fa47

import Mathlib
import Definitions.hex_8f.hex_89.Def_Formalism_PeriodIntegrals_DivisionRowsRationalLattice
import Definitions.hex_8e.hex_ae.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IdempotentTransfer_DvTransferMain
import Definitions.hex_81.hex_9e.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_DvTransfer
import Theorems.hex_99.hex_91.Thm_PI_Dv_Tr_dvTransfer_main


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem _root_.solution : PI.Dv.Conclusion4a := PI.Dv.Tr.dvTransfer_main
