-- Prove2me | solution 1 for Formalism.L2.SG.Pf.absConvC_outright
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T01:16:04.347484+00:00
-- url     : https://prove2.me/submissions/37f67b8c-314f-4fdf-a2b8-c8fc278a7263

import Definitions.hex_55.hex_bc.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SlabFinal
import Definitions.hex_f6.hex_ff.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SlabMajPtPf
import Definitions.hex_71.hex_78.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SlabCountPfFinal
import Definitions.hex_19.hex_db.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SlabClosed
import Theorems.hex_ff.hex_54.Thm_Formalism_L2_SG_Pf_ooLintSumC_outright
import Theorems.hex_dc.hex_cf.Thm_Formalism_L2_SG_Pf_absConvC_holds_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf
namespace Formalism.L2.SG.Pf
theorem _root_.solution : Formalism.L2.SG.Full.AbsConvC := absConvC_holds_of ooLintSumC_outright
end Formalism.L2.SG.Pf
