-- Prove2me | solution 1 for Formalism.L2.SG.Pf.RegroupPf.phase_well_defined_all_words
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T16:12:13.584476+00:00
-- url     : https://prove2.me/submissions/37943ce2-8518-4132-8d5d-7a021097a6df

import Definitions.hex_ba.hex_5d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RegroupPf
import Definitions.hex_02.hex_a4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_HermitianETransportInvariant
import Definitions.hex_f4.hex_19.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RegroupPfWellDef
import Theorems.hex_73.hex_b3.Thm_Formalism_L2_SG_Pf_phWellDef_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.RegroupPf
open Formalism.BasicNotions
namespace Formalism.L2.SG.Pf.RegroupPf
theorem _root_.solution : PhWellDefC := fun _ X _ u _ => Formalism.L2.SG.Pf.phWellDef_holds X u
end Formalism.L2.SG.Pf.RegroupPf
