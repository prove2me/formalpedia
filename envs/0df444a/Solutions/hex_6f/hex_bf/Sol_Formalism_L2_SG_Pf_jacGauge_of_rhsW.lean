-- Prove2me | solution 1 for Formalism.L2.SG.Pf.jacGauge_of_rhsW
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T21:39:11.757562+00:00
-- url     : https://prove2.me/submissions/cfa59f1c-45d4-4d86-a794-004d08ee4869

import Mathlib
import Definitions.hex_f4.hex_3b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacGaugeOfSandwichRhsWLim
import Definitions.hex_5e.hex_60.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacConstSandwich
import Definitions.hex_20.hex_05.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_BruhatHaarProved
import Theorems.hex_00.hex_d1.Thm_Formalism_L2_SG_Pf_jacGauge_of_sandwich_rhsWLim
import Theorems.hex_01.hex_20.Thm_P2M_Formalism_L2_SG_Pf_BH_sandwich__ba9047ddddd6


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf
namespace Formalism.L2.SG.Pf
theorem _root_.solution (hL : WB.RhsWLim) : JacGauge := jacGauge_of_sandwich_rhsWLim BH.sandwich' hL
end Formalism.L2.SG.Pf
