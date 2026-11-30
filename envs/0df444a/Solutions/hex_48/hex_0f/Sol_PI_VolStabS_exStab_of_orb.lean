-- Prove2me | solution 1 for PI.VolStabS.exStab_of_orb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T13:54:14.499666+00:00
-- url     : https://prove2.me/submissions/753c6187-4bd0-491b-8a80-86e1bb23211f

import Definitions.hex_23.hex_33.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_ExStabU
import Definitions.hex_52.hex_8a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_TopoClose
import Definitions.hex_1a.hex_fd.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_ExStabNu
import Definitions.hex_36.hex_44.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_ExStabFin
import Theorems.hex_d7.hex_c6.Thm_PI_VolStabS_exStab_of_U
import Theorems.hex_8a.hex_a7.Thm_PI_VolStabS_lcscPolish_holds
import Theorems.hex_1c.hex_6e.Thm_PI_VolStabS_secCtblW_holds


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
theorem _root_.solution (hO : OrbTup) (hI : NuInv) (hF : NuFin) (hN : NuNeZero) : ExStab :=
  exStab_of_U secCtblW_holds lcscPolish_holds hO hI hF hN
end PI.VolStabS
