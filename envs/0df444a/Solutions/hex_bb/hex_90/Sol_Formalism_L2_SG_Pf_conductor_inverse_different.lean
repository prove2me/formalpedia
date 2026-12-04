-- Prove2me | solution 1 for Formalism.L2.SG.Pf.conductor_inverse_different
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T20:19:28.598964+00:00
-- url     : https://prove2.me/submissions/88d99ad1-94fb-4987-b372-64de9e3169e7

import Mathlib
import Definitions.hex_09.hex_11.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_CondAllOf
import Definitions.hex_bb.hex_de.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocTrDual
import Definitions.hex_9d.hex_4f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_CondAllPf
import Theorems.hex_2d.hex_ef.Thm_Formalism_L2_SG_Pf_LocTr_local_trace_duality
import Theorems.hex_77.hex_37.Thm_Formalism_L2_SG_Pf_condAll_of_locTrDual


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
theorem _root_.solution : Formalism.L2.SG.Pf.NcVal.CondAll := condAll_of_locTrDual LocTr.local_trace_duality
end Formalism.L2.SG.Pf
