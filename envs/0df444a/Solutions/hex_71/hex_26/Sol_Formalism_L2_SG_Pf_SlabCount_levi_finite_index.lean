-- Prove2me | solution 1 for Formalism.L2.SG.Pf.SlabCount.levi_finite_index
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T22:32:20.051728+00:00
-- url     : https://prove2.me/submissions/3ab075bc-bac9-46c6-9adf-c0f2d4b3ee64

import Definitions.hex_20.hex_8f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SlabCountPfLeviAlg
import Definitions.hex_21.hex_f2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SlabCountPfLeviWFin
import Definitions.hex_23.hex_45.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SlabCountPfSratZ
import Definitions.hex_50.hex_db.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SlabCountPfLeviPos
import Definitions.hex_d8.hex_d9.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SlabCountPfLeviGlue
import Theorems.hex_67.hex_5d.Thm_Formalism_L2_SG_Pf_SlabCount_leviFinC_of_pos
import Theorems.hex_8a.hex_7c.Thm_Formalism_L2_SG_Pf_SlabCount_levi_totally_positive_definite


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
theorem _root_.solution : LeviFinC :=
  leviFinC_of_pos levi_totally_positive_definite
end Formalism.L2.SG.Pf.SlabCount
