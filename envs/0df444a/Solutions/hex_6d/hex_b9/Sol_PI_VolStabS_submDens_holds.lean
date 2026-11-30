-- Prove2me | solution 1 for PI.VolStabS.submDens_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T13:03:16.178408+00:00
-- url     : https://prove2.me/submissions/a2fef99d-a7af-4f03-b821-d1e1337f07ae

import Mathlib
import Definitions.hex_c2.hex_f4.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_DensInfCV
import Definitions.hex_7e.hex_ab.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_DensInfTop
import Theorems.hex_d4.hex_5a.Thm_PI_VolStabS_submLocal_holds
import Theorems.hex_b4.hex_ed.Thm_PI_VolStabS_submDens_of_local


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.VolStabS
namespace PI.VolStabS
theorem _root_.solution : SubmDens := submDens_of_local submLocal_holds
end PI.VolStabS
