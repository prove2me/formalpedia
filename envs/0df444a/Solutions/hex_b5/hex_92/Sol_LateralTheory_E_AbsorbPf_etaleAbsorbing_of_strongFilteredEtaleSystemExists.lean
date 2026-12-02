-- Prove2me | solution 1 for LateralTheory.E.AbsorbPf.etaleAbsorbing_of_strongFilteredEtaleSystemExists
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T16:36:14.121166+00:00
-- url     : https://prove2.me/submissions/3d13577d-1e98-4a94-9d51-88bf862f3c6f

import Definitions.hex_22.hex_5e.Def_Development_EtaleCohomology_EtaleSheaves_StrictHenselColimits_ColimOf
import Definitions.hex_b7.hex_b6.Def_Development_EtaleCohomology_EtaleSheaves_AbsorbPf
import Theorems.hex_f6.hex_59.Thm_LateralTheory_E_AbsorbPf_Absorb_of
import Theorems.hex_ce.hex_48.Thm_LateralTheory_E_AbsorbPf_Sys_of

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits LateralTheory.E.t_E3Cut
open LateralTheory LateralTheory.E LateralTheory.E.AbsorbPf
namespace LateralTheory.E.AbsorbPf
theorem _root_.solution (h2 : Sys2) : LateralTheory.E.ColimPf.Absorb := Absorb_of (Sys_of h2)
end LateralTheory.E.AbsorbPf
