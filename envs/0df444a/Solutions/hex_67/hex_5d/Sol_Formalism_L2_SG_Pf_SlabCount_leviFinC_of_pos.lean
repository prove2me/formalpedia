-- Prove2me | solution 1 for Formalism.L2.SG.Pf.SlabCount.leviFinC_of_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T20:36:13.946153+00:00
-- url     : https://prove2.me/submissions/58303c0f-0c6e-4987-836a-65792df768e9

import Definitions.hex_20.hex_8f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SlabCountPfLeviAlg
import Definitions.hex_21.hex_f2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SlabCountPfLeviWFin
import Definitions.hex_23.hex_45.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SlabCountPfSratZ
import Definitions.hex_50.hex_db.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SlabCountPfLeviPos
import Definitions.hex_d8.hex_d9.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SlabCountPfLeviGlue
import Theorems.hex_b4.hex_cb.Thm_Formalism_L2_SG_Pf_SlabCount_leviFinC_of
import Theorems.hex_f3.hex_be.Thm_Formalism_L2_SG_Pf_SlabCount_leviStabFinC_of
import Theorems.hex_3a.hex_31.Thm_Formalism_L2_SG_Pf_SlabCount_leviWFinC_of
import Theorems.hex_ff.hex_fd.Thm_Formalism_L2_SG_Pf_SlabCount_rational_z_condition_holds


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
theorem _root_.solution (hP : LeviPosC) : LeviFinC :=
  leviFinC_of (leviStabFinC_of (leviWFinC_of hP) rational_z_condition_holds)
end Formalism.L2.SG.Pf.SlabCount
