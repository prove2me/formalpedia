-- Prove2me | solution 1 for Formalism.L2.SG.Pf.SlabCount.countC_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T22:39:53.87868+00:00
-- url     : https://prove2.me/submissions/654e0a2b-4285-4649-8428-0a62e19f99d8

import Definitions.hex_d8.hex_d9.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SlabCountPfLeviGlue
import Definitions.hex_50.hex_db.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SlabCountPfLeviPos
import Definitions.hex_1d.hex_3c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SlabCountPf
import Definitions.hex_71.hex_78.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SlabCountPfFinal
import Theorems.hex_49.hex_b9.Thm_Formalism_L2_SG_Pf_SlabCount_countC_of_leviFin
import Theorems.hex_71.hex_26.Thm_Formalism_L2_SG_Pf_SlabCount_levi_finite_index


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.SlabCount
namespace Formalism.L2.SG.Pf.SlabCount
theorem _root_.solution : Formalism.L2.SG.Pf.Slab.CountC := countC_of_leviFin levi_finite_index
end Formalism.L2.SG.Pf.SlabCount
