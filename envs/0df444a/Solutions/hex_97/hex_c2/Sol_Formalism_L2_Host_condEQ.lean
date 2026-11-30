-- Prove2me | solution 1 for Formalism.L2.Host.condEQ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T09:30:16.828097+00:00
-- url     : https://prove2.me/submissions/9ea35e57-236c-4d29-80d5-f9431ad9a042

import Definitions.hex_14.hex_f0.Def_Formalism_LocalToGlobal_UnitaryNorms_MemFIffReal
import Definitions.hex_a2.hex_20.Def_Formalism_LocalToGlobal_UnitaryNorms_PowValCast
import Definitions.hex_60.hex_89.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_HostRam
import Definitions.hex_d8.hex_ad.Def_Formalism_LocalToGlobal_UnitaryNorms_ExistsCycAct
import Theorems.hex_96.hex_6f.Thm_Formalism_L2_Host_condEQ_of

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IntermediateField
open Formalism Formalism.L2 Formalism.L2.Host
open Formalism.BasicNotions Formalism.FrobeniusOrbits
variable {R : Ranks} (H : Formalism.BasicNotions.Host R)
namespace Formalism.L2.Host
theorem _root_.solution : H.CondEQ := condEQ_of H.toHostAx H.flPS H.QS_exact
end Formalism.L2.Host
