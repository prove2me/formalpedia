-- Prove2me | solution 1 for Formalism.L2.SG.Pf.bruhatHaar_of_sandwich_volLim
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T20:48:52.619851+00:00
-- url     : https://prove2.me/submissions/3c9fa517-2cd8-45cd-9584-10ff2ca74d39

import Mathlib
import Definitions.hex_ac.hex_1b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacConstWbGlue
import Definitions.hex_84.hex_cb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacConstAll
import Theorems.hex_12.hex_99.Thm_Formalism_L2_SG_Pf_BH_gaugeShift
import Theorems.hex_1c.hex_48.Thm_Formalism_L2_SG_Pf_GE_bruhatHaar_of_rhsHaar
import Theorems.hex_cc.hex_96.Thm_Formalism_L2_SG_Pf_GE_rhsHaar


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
open Formalism.L2.SG.Pf.BH Formalism.L2.SG.Pf.WB Formalism.L2.SG.Pf.GE
namespace Formalism.L2.SG.Pf
theorem _root_.solution (hS : Sandwich) (hV : VolLim) : BruhatHaar :=
  bruhatHaar_of_rhsHaar rhsHaar gaugeShift hS hV
end Formalism.L2.SG.Pf
