-- Prove2me | solution 1 for Formalism.L2.G.Cmp.withVram_def
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T04:01:51.215121+00:00
-- url     : https://prove2.me/submissions/3a5476aa-3fe9-4d44-9b1e-c0b3588ee9e1

import Definitions.hex_b6.hex_ab.Def_Formalism_LocalRingCardinality_DataKerP
import Definitions.hex_0f.hex_b5.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_IsComplRatCompl
import Definitions.hex_15.hex_9c.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_ChainFirstChainK

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.G Formalism.BasicNotions NumberField
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Cmp
variable {D : D7} (c : LatCmp D)
namespace Formalism.L2.G.Cmp
theorem _root_.solution (Y : LatInst D) : c.VramDef (withVram c Y) := fun _ _ _ => rfl
end Formalism.L2.G.Cmp
