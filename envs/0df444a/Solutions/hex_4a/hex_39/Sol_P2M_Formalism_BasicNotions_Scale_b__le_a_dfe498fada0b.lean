-- Prove2me | solution 1 for P2M_Formalism_BasicNotions_Scale_b__le_a_dfe498fada0b
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T06:54:02.650037+00:00
-- url     : https://prove2.me/submissions/8e316a4c-0908-4f41-b576-703cf74ea16d

import Definitions.hex_64.hex_09.Def_Formalism_LocalRingCardinality_DataParams
import Definitions.hex_00.hex_2f.Def_Formalism_LocalRingCardinality_DataGatTies
import Definitions.hex_ca.hex_93.Def_Formalism_SharpRestriction_GrowthBounds_ObjPol
import Definitions.hex_3d.hex_41.Def_Formalism_LocalRingCardinality_ColumnWeightSpreadOffTop
import Theorems.hex_54.hex_07.Thm_Formalism_BasicNotions_Scale_a_pos
import Theorems.hex_dd.hex_00.Thm_P2M_Formalism_BasicNotions_Scale_one_le_X__e65f810b33e9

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
open Formalism.BasicNotions.Scale
variable (s : Scale)
namespace Formalism.BasicNotions.Scale
theorem _root_.solution : s.b' ≤ s.a := div_le_self s.a_pos.le s.one_le_X'
end Formalism.BasicNotions.Scale
