-- Prove2me | solution 1 for MassDataMassesW.kCompactOpen_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T12:48:26.107079+00:00
-- url     : https://prove2.me/submissions/a80b6bbb-928c-403f-8329-4b5d890703ee

import Definitions.hex_86.hex_53.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MassComputations_AlgebraMapMemOv
import Definitions.hex_f7.hex_9c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MassComputations_ContinuousCrdAllSymm
import Theorems.hex_fd.hex_fd.Thm_MassDataMassesW_KCptW_stdHatOpen_holds
import Theorems.hex_d4.hex_68.Thm_MassDataMassesW_KCptW_stdHatCompact_holds
import Theorems.hex_b6.hex_28.Thm_MassDataMassesW_kCompactOpen_of_std


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MassDataMassesW
namespace MassDataMassesW
theorem _root_.solution : KCompactOpen :=
  kCompactOpen_of_std @KCptW.stdHatOpen_holds @KCptW.stdHatCompact_holds
end MassDataMassesW
