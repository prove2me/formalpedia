-- Prove2me | solution 1 for Formalism.L2.SG.TermOp.Vanish.avgCore
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T09:00:42.198778+00:00
-- url     : https://prove2.me/submissions/ba6ce31c-a3eb-4ed7-a98e-08dd917b4744

import Mathlib
import Definitions.hex_3d.hex_7e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_Vanish
import Definitions.hex_33.hex_61.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LieAveraging_AvgCore
import Definitions.hex_c0.hex_9a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LieAveraging_LsSetresAvgW
import Theorems.hex_68.hex_8c.Thm_Formalism_L2_SG_AvgPf_avg_core


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.TermOp Formalism.L2.SG.TermOp.Vanish
namespace Formalism.L2.SG.TermOp.Vanish
theorem _root_.solution : AvgCore :=
  fun G _ _ _ _ _ _ _ _ μ _ _ R Γ V _ _ χ f Ω hR hΓR hdisc hcpt _ hχm hχΓ hχne hf hΩ =>
    Formalism.L2.SG.AvgPf.avg_core G μ R Γ V χ f Ω hR hΓR hdisc hcpt hχm hχΓ hχne hf hΩ
end Formalism.L2.SG.TermOp.Vanish
