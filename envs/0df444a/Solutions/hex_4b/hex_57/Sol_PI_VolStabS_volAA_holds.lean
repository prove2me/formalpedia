-- Prove2me | solution 1 for PI.VolStabS.volAA_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T15:29:13.080216+00:00
-- url     : https://prove2.me/submissions/218615db-4e4f-4193-8fca-e7b89bdcea46

import Mathlib
import Definitions.hex_fb.hex_4d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_LocDensVolTop
import Definitions.hex_af.hex_5f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_LocDensChLift
import Definitions.hex_b4.hex_47.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_LocDensVolDone
import Theorems.hex_cb.hex_6a.Thm_PI_VolStabS_chLift_holds
import Theorems.hex_db.hex_49.Thm_PI_VolStabS_volAA_of_lift


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PI PI.VolStabS
namespace PI.VolStabS
theorem _root_.solution : VolAA := volAA_of_lift chLift_holds
end PI.VolStabS
