-- Prove2me | solution 1 for Formalism.BasicNotions.Ranks.one_le_n
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T05:37:42.376818+00:00
-- url     : https://prove2.me/submissions/4a24dcda-b550-448e-a091-26cbe6b9e353

import Definitions.hex_64.hex_09.Def_Formalism_LocalRingCardinality_DataParams
import Definitions.hex_00.hex_2f.Def_Formalism_LocalRingCardinality_DataGatTies
import Definitions.hex_ca.hex_93.Def_Formalism_SharpRestriction_GrowthBounds_ObjPol
import Definitions.hex_3d.hex_41.Def_Formalism_LocalRingCardinality_ColumnWeightSpreadOffTop

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.G Formalism.FrobeniusOrbits
noncomputable section
open Formalism Formalism.BasicNotions
namespace Formalism.BasicNotions
namespace Ranks
theorem _root_.solution (R : Ranks) : 1 ≤ R.n := R.ord_pos
end Ranks
end Formalism.BasicNotions
